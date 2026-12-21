import SupportGeneric
import SupportContact

/-! A closed set of possible contacts for almost every upper slope
meets every face. The opposite half of the normal circle follows by
symmetry, and the horizontal normals by closure. -/
open Set MeasureTheory Filter Matheron.Boundary Matheron.Liu Matheron.DoubleTilt Matheron.FourRays
open scoped RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Profile
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "P" => ℝ × ℝ
variable {S : Set X}

private theorem chart_normals (e : X ≃L[ℝ] P) :
    ∃ f : X → X, Continuous f ∧ Function.Surjective f ∧
      ∀ b t : ℝ, ∀ z, ⟪f (b • (unit2 0 + t • unit2 1)),z⟫ =
        b * (t*(e z).1+(e z).2) := by
  let x := (InnerProductSpace.toDual ℝ X).symm
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp e.toContinuousLinearMap)
  let y := (InnerProductSpace.toDual ℝ X).symm
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp e.toContinuousLinearMap)
  have ex (z : X) : ⟪x,z⟫ = (e z).1 := by unfold x; rw [InnerProductSpace.toDual_symm_apply]; rfl
  have ey (z : X) : ⟪y,z⟫ = (e z).2 := by unfold y; rw [InnerProductSpace.toDual_symm_apply]; rfl
  let f (u : X) := u 1 • x + u 0 • y
  have ev (u z : X) : ⟪f u,z⟫ = u 1*(e z).1 + u 0*(e z).2 := by
    unfold f
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,ex,ey]
  refine ⟨f,by unfold f; fun_prop,?_,?_⟩
  · intro n
    let a := ⟪n,e.symm (1,0)⟫
    let b := ⟪n,e.symm (0,1)⟫
    refine ⟨b • unit2 0 + a • unit2 1,?_⟩
    apply ext_inner_right ℝ
    intro z
    have split : (e z).1 • e.symm (1,0) + (e z).2 • e.symm (0,1) = z := by
      apply e.injective
      rw [map_add,map_smul,map_smul,e.apply_symm_apply,e.apply_symm_apply]
      exact Prod.ext (by simp) (by simp)
    calc
      _ = (e z).1*a + (e z).2*b := by rw [ev]; simp [unit2,mul_comm]
      _ = ⟪n,(e z).1 • e.symm (1,0) + (e z).2 • e.symm (0,1)⟫ := by
        simp only [inner_add_right,real_inner_smul_right,a,b]
      _ = _ := by rw [split]
  intro b t z
  rw [ev]
  simp [unit2,mul_add,mul_assoc]

private theorem grid_covers (body : Body S) (sym : -S = S) (e : X ≃L[ℝ] P)
    (k : Width (e '' S) 1) {r : ℝ} (hit : ∀ᵐ t : ℝ, gridHit r (absc (e '' S) t)) :
    ∀ n : X, hitsLevel S {z ∈ S | gridHit r (e z).1} n := by
  let L := {z ∈ S | gridHit r (e z).1}
  have c₁ : IsClosed {z : X | Real.cos (r*(1-(e z).1)) = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have c₂ : IsClosed {z : X | Real.cos (r*(1+(e z).1)) = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have kl : IsCompact L := body.compact.inter_right (c₁.union c₂)
  have neg {x : X} (hx : x ∈ S) : -x ∈ S := by rw [← sym]; exact neg_mem_neg.mpr hx
  obtain ⟨f,cf,sur,ev⟩ := chart_normals e
  have den : Dense (f ⁻¹' {n | hitsLevel S L n}) := by
    apply dense_normals (Measure.dense_of_ae hit)
    intro t ht b nb
    obtain ⟨x,hx,eq⟩ := k.contact t
    have first : (e x).1 = absc (e '' S) t := congrArg Prod.fst eq
    have phase : gridHit r (e x).1 := by rw [first]; exact ht
    have high (z : X) (hz : z ∈ S) :
        t*(e z).1+(e z).2 ≤ t*(e x).1+(e x).2 := by
      rw [eq]
      exact (k.le_sup t (mem_image_of_mem e hz)).trans_eq (by dsimp only; ring)
    rcases lt_or_gt_of_ne nb with n|p
    · have low : gridHit r (e (-x)).1 := by
        rw [map_neg,Prod.fst_neg,gridHit,sub_neg_eq_add,← sub_eq_add_neg]
        rcases phase with h|h
        · exact Or.inr h
        exact Or.inl h
      refine ⟨-x,⟨neg hx,low⟩,fun y hy => ?_⟩
      have h := mul_le_mul_of_nonpos_left (high (-y) (neg hy)) n.le
      rw [← ev b t x,← ev b t (-y),inner_neg_right] at h
      rw [inner_neg_right]
      linarith only [h]
    refine ⟨x,⟨hx,phase⟩,fun y hy => ?_⟩
    rw [ev,ev]
    exact mul_le_mul_of_nonneg_left (high y hy) p.le
  intro n
  obtain ⟨u,rfl⟩ := sur n
  exact ((level_closed S kl).preimage cf).closure_subset (den u)

theorem generic_frame (body : Body S) (sym : -S = S) (bad : ¬ FourHull S) :
    ∃ (e : X ≃L[ℝ] P) (u : X), (∀ z, (e z).1 = ⟪u,z⟫) ∧ supportValue S 0 u = 1 ∧
      Width (e '' S) 1 ∧ ∀ r : ℝ, 0 < r →
        ¬ ∀ᵐ t : ℝ, Real.cos (r*(1-absc (e '' S) t)) = 1 ∨
          Real.cos (r*(1+absc (e '' S) t)) = 1 := by
  obtain ⟨u,one,miss⟩ := generic_axis body sym bad
  have nu : u ≠ 0 := by
    obtain ⟨h,val,_⟩ := support_norm body sym
    rintro rfl
    rw [← val,map_zero] at one
    exact zero_ne_one one
  obtain ⟨_,e,axis,panel⟩ := panel_axis body sym nu
  have first (z : X) : (e z).1 = ⟪u,z⟫ := by simpa only [one,div_one] using axis z
  have k : Width (e '' S) 1 := ⟨panel.compact,panel.convex,zero_le_one,panel.proj⟩
  refine ⟨e,u,first,one,k,fun r pr hit => ?_⟩
  obtain ⟨p,⟨hp,n,strict⟩,out⟩ := miss r pr
  obtain ⟨x,hx,top⟩ := grid_covers body sym e k (r := r) hit n
  have same : x = p := by
    by_contra ne
    exact (strict x hx.1 ne).not_ge (top p hp)
  apply out
  rw [← first p,← same]
  exact hx.2

end Matheron.Profile
