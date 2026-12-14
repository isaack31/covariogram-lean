import SignVariation

open Set Metric MeasureTheory ConvexBody
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.Mean
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "S" => sphere (0 : V) 1

/-- Subtract the support function of the horizontal projection. -/
def residual (R : V →L[ℝ] V) (T : ConvexBody V) : C(V,ℝ) :=
  supportTest T - (supportTest T).comp ⟨R,R.continuous⟩

private theorem density (R : V →L[ℝ] V) (f : C(V,ℝ)) (zero : ∀ u, f (R u) = 0)
    {ε : ℝ} (pos : 0 < ε) : ∃ T U : ConvexBody V,
    ∀ x ∈ S, |f x - (residual R T - residual R U) x| ≤ ε * (1 + ‖R‖) := by
  let g : C(S,ℝ) := f.comp ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨w,hw,close⟩ := Metric.mem_closure_iff.mp
    (Convex.dense_supportFunDiffSubmodule (E := V) g) ε pos
  obtain ⟨T,U,rfl⟩ := Convex.mem_supportFunDiffSubmodule_iff.mp hw
  rw [ContinuousMap.dist_lt_iff pos] at close
  let D := fun x => T.innerSupportFun x - U.innerSupportFun x
  have near (x : V) (hx : ‖x‖ = 1) : |f x - D x| ≤ ε := by
    have e := close ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
    rw [Real.dist_eq] at e
    exact e.le
  have small (x : V) : |D (R x)| ≤ ε * ‖R x‖ := by
    by_cases h : R x = 0
    · simp [D,h]
    have p := norm_pos_iff.mpr h
    have u : ‖R (‖R x‖⁻¹ • x)‖ = 1 := by
      rw [map_smul,norm_smul_of_nonneg (by positivity),inv_mul_cancel₀ p.ne']
    have b := near _ u
    rw [zero,zero_sub,abs_neg,map_smul] at b
    have sc : D (‖R x‖⁻¹ • R x) = ‖R x‖⁻¹ * D (R x) := by
      simp only [D,innerSupportFun_smul_of_nonneg _ _ (inv_nonneg.mpr p.le),mul_sub]
    rw [sc,abs_mul,abs_of_pos (inv_pos.mpr p),inv_mul_le_iff₀ p] at b
    exact b.trans_eq (mul_comm _ _)
  refine ⟨T,U,?_⟩
  intro x hx
  have u := mem_sphere_zero_iff_norm.mp hx
  have bound := R.le_opNorm x
  rw [u,mul_one] at bound
  have e : f x - (residual R T - residual R U) x = f x - D x + D (R x) := by
    simp only [residual,supportTest,D,ContinuousMap.sub_apply,ContinuousMap.comp_apply,
      ContinuousMap.coe_mk]
    ring
  rw [e,mul_add,mul_one]
  exact (abs_add_le _ _).trans (add_le_add (near x u)
    ((small x).trans (mul_le_mul_of_nonneg_left bound pos.le)))

/-- Extension from support functions to all continuous odd tests
vanishing on the horizontal covectors. -/
theorem localized {μ : Measure V} [IsFiniteMeasure μ] {R : V →L[ℝ] V}
    (h : ∀ T, areaTest μ (residual R T) = areaTest μ (reflect (residual R T)))
    {f : C(V,ℝ)} (odd : Antisymmetric f) (zero : ∀ u, f (R u) = 0) : areaTest μ f = 0 := by
  let one : C(V,ℝ) := ContinuousMap.const _ 1
  let a := areaTest μ one
  have est (ε : ℝ) (pos : 0 < ε) : |areaTest μ f| ≤ ε * ((1+‖R‖)*|a|) := by
    obtain ⟨T,U,b⟩ := density R f zero pos
    let d := residual R T - residual R U
    have j : areaTest μ d = areaTest μ (reflect d) := by
      rw [show reflect d = reflect (residual R T) - reflect (residual R U) from rfl,
        map_sub,map_sub,h T,h U]
    let m := ε * (1+‖R‖)
    have z (x : V) (hx : x ∈ S) :
        |(f-d) x| ≤ m ∧ |(f+reflect d) x| ≤ m := by
      have t := b (-x) (by simpa [mem_sphere] using hx)
      change |f (-x) - d (-x)| ≤ m at t
      rw [odd,← neg_add',abs_neg] at t
      exact ⟨b x hx,t⟩
    have bound (g : C(V,ℝ)) (hg : ∀ x ∈ S, |g x| ≤ m) : |areaTest μ g| ≤ m * a := by
      have le := area_mono μ (f := g) (g := m • one)
        (fun x hx => by simpa [one] using (abs_le.mp (hg x hx)).2)
      have ge := area_mono μ (f := -(m • one)) (g := g)
        (fun x hx => by simpa [one] using (abs_le.mp (hg x hx)).1)
      rw [map_smul,smul_eq_mul] at le
      rw [map_neg,map_smul,smul_eq_mul] at ge
      exact abs_le.mpr ⟨ge,le⟩
    have l := bound (f-d) fun x hx => (z x hx).1
    have r := bound (f+reflect d) fun x hx => (z x hx).2
    rw [map_sub,j] at l
    rw [map_add] at r
    rw [← mul_assoc]
    have pm : 0 < m := by unfold m; positivity
    refine le_trans (b := m*a) ?_ (mul_le_mul_of_nonneg_left (le_abs_self a) pm.le)
    exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp l).1,(abs_le.mp l).2,
      (abs_le.mp r).1,(abs_le.mp r).2])
  apply abs_nonpos_iff.mp
  apply le_of_forall_pos_le_add
  intro δ hd
  let C := (1+‖R‖)*|a|
  have p : 0 < C+1 := by unfold C; positivity
  have e := est (δ / (C+1)) (div_pos hd p)
  rw [zero_add]
  exact e.trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (div_pos hd p).le).trans_eq (div_mul_cancel₀ _ p.ne'))

end Matheron.Mean
