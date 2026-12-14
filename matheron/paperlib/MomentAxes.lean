import AffineCopies

open Set Metric Module
open scoped Pointwise
noncomputable section
namespace Matheron.Fibre.Modes
local notation "E₆" => EuclideanSpace ℝ (Fin 6)

/-- An intrinsic condition on the fibres in a shared plane. Each template
is given relative to its symmetry centre. The linear part and constant of
the affine height can be chosen independently for each family. -/
def HomotheticSections (P : Set E₆) (p z : E₆ →ₗ[ℝ] Base) (l : Base →ₗ[ℝ] ℝ)
    (r : Base → ℝ) : Prop :=
  ∃ C : Set Base, IsCompact C ∧ Convex ℝ C ∧ (interior C).Nonempty ∧ -C = C ∧
    ∃ (f : Base →ₗ[ℝ] ℝ) (a : ℝ), ∀ x ∈ p '' P, 0 ≤ r x ∧
      ∃ d : Base, l d = f x + a ∧ planeSection P p z x = {d} + r x • C

theorem height_axes {l : Base →ₗ[ℝ] ℝ} (hl : l ≠ 0) :
    ∃ e : Base ≃ₗ[ℝ] Base, ∀ x, height (e x) = l x := by
  have axes (x : Base) : l x = x.1*l (1,0) + x.2*l (0,1) := by
    have e : x.1 • ((1,0) : Base) + x.2 • ((0,1) : Base) = x := by
      ext <;> simp
    simpa only [map_add,map_smul,smul_eq_mul] using congrArg l e.symm
  have aux : ∃ m : Base →ₗ[ℝ] ℝ, ∀ x, l x = 0 → m x = 0 → x = 0 := by
    by_cases h : l (1,0) = 0
    · have a : l (0,1) ≠ 0 := by
        intro j
        apply hl
        exact LinearMap.ext fun x => by rw [axes x,h,j];simp
      refine ⟨LinearMap.fst ℝ ℝ ℝ,fun x hx ex => Prod.ext ex ?_⟩
      rw [axes x,h,mul_zero,zero_add] at hx
      exact (mul_eq_zero.mp hx).resolve_right a
    · refine ⟨LinearMap.snd ℝ ℝ ℝ,fun x hx ex => Prod.ext ?_ ex⟩
      change x.2 = 0 at ex
      rw [axes x,ex,zero_mul,add_zero] at hx
      exact (mul_eq_zero.mp hx).resolve_right h
  obtain ⟨m,hm⟩ := aux
  let T := (l-m).prod m
  have hi : Function.Injective T := by
    intro x y he
    have u : l x - m x = l y - m y := congrArg Prod.fst he
    have v : m x = m y := congrArg Prod.snd he
    apply sub_eq_zero.mp
    exact hm _ (by rw [map_sub];linarith) (by rw [map_sub,v,sub_self])
  exact ⟨LinearEquiv.ofInjectiveEndo T hi,fun x => sub_add_cancel _ _⟩

theorem normalize_shape {C : Set Base} (k : IsCompact C) (v : Convex ℝ C)
    (n : (interior C).Nonempty) (s : -C = C) :
    ∃ d : ℝ, 0 < d ∧ Shape (d⁻¹ • C) := by
  obtain ⟨x,hx⟩ := n
  have neg : -x ∈ interior C := by
    have h : IsOpen (-interior C) := isOpen_interior.neg
    have i : -interior C ⊆ C := by
      intro y hy
      rw [← s]
      change -y ∈ C
      exact interior_subset (show -y ∈ interior C from hy)
    exact interior_maximal i h (neg_mem_neg.mpr hx)
  have zero : (0 : Base) ∈ interior C := by
    simpa only [midpoint_neg_self] using v.interior.midpoint_mem neg hx
  obtain ⟨h,hh,le⟩ := (k.image height.continuous_of_finiteDimensional).exists_isMaxOn
    (Nonempty.image height ⟨_,interior_subset zero⟩) continuous_id.continuousOn
  have opp (t) (ht : t ∈ height '' C) : -t ∈ height '' C := by
    rw [← s,image_neg]
    exact neg_mem_neg.mpr ht
  have hp : 0 < h := by
    obtain ⟨ε,hε,u⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp zero)
    have q : (ε/2,0) ∈ ball (0 : Base) ε := by
      rw [mem_ball,dist_zero_right,Prod.norm_def]
      simp [Real.norm_eq_abs,abs_of_pos hε,hε]
    exact lt_of_lt_of_le (show (0:ℝ) < ε/2 + 0 by linarith)
      (le (mem_image_of_mem height (u q)))
  have e : height '' C = Icc (-h) h := by
    refine Subset.antisymm (fun y hy => ⟨?_,le hy⟩)
      ((v.linear_image height).isPreconnected.ordConnected.out (opp h hh) hh)
    have : -y ≤ h := le (opp y hy)
    linarith
  refine ⟨h/2,by positivity,k.smul _,v.smul _,?_,?_,?_⟩
  · rw [interior_smul₀ (by positivity : (h/2)⁻¹ ≠ 0)]
    exact ⟨0,zero,smul_zero _⟩
  · rw [← smul_set_neg,s]
  · rw [image_smul_set,e,LinearOrderedField.smul_Icc (by positivity)]
    congr 1 <;> field_simp

theorem HomotheticSections.aligned {P : Set E₆} {p z : E₆ →ₗ[ℝ] Base}
    {l : Base →ₗ[ℝ] ℝ} {r : Base → ℝ} (h : HomotheticSections P p z l r)
    {e : Base ≃ₗ[ℝ] Base} (he : ∀ x, height (e x) = l x) :
    ∃ d : ℝ, 0 < d ∧ ∃ C, AffineCopies P p (e.toLinearMap.comp z) C (fun x => d * r x) := by
  obtain ⟨C,k,v,⟨x,hx⟩,s,f,a,j⟩ := h
  have m : (interior (e '' C)).Nonempty :=
    ⟨e x,e.toContinuousLinearEquiv.isOpenMap.image_interior_subset C (mem_image_of_mem e hx)⟩
  obtain ⟨d,hd,i⟩ := normalize_shape (k.image e.toLinearMap.continuous_of_finiteDimensional)
    (v.linear_image e.toLinearMap) m (by rw [← image_neg,s])
  refine ⟨d,hd,_,i,f,a,?_⟩
  intro y hy
  obtain ⟨u,t,ht,b⟩ := j y hy
  refine ⟨mul_nonneg hd.le u,e t,(he t).trans ht,?_⟩
  have a : planeSection P p (e.toLinearMap.comp z) y = e '' planeSection P p z y := by
    rw [planeSection,planeSection,image_image];rfl
  rw [a,b,image_add,image_singleton,image_smul_set,smul_smul]
  rw [show d*r y*d⁻¹ = r y by field_simp]
  rfl

end Matheron.Fibre.Modes
