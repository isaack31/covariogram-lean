import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Algebra.Group.Pointwise

/-! A subspace containing no strictly positive function admits a
single annihilating probability, without a countability restriction. -/
open Set MeasureTheory
open scoped CompactlySupported Pointwise
noncomputable section
namespace Matheron.Boundary

theorem positive_law {Z : Type} [TopologicalSpace Z] [T2Space Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (S : Submodule ℝ C(Z,ℝ))
    (bad : ∀ g ∈ S, ∃ x, g x ≤ 0) :
    ∃ μ : Measure Z, IsProbabilityMeasure μ ∧ ∀ g ∈ S, (∫ x, g x ∂μ) = 0 := by
  let U := {f : C(Z,ℝ) | MapsTo f univ (Ioi 0)}
  have op : IsOpen U := ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ isOpen_Ioi
  have cv : Convex ℝ U := by
    intro f hf g hg a b ha hb e x hx
    exact (convex_Ioi (𝕜 := ℝ) (0:ℝ)) (hf hx) (hg hx) ha hb e
  have out : (0 : C(Z,ℝ)) ∉ U - (S : Set C(Z,ℝ)) := by
    rintro ⟨f,hf,g,hg,e⟩
    rw [sub_eq_zero.mp e] at hf
    obtain ⟨x,hx⟩ := bad g hg
    exact hx.not_gt (hf (mem_univ x))
  obtain ⟨F,sep⟩ := geometric_hahn_banach_point_open (cv.sub S.convex) op.sub_right out
  simp only [map_zero] at sep
  have one : (1:C(Z,ℝ)) ∈ U := by intro x _; exact (zero_lt_one : (0:ℝ) < 1)
  have pos₁ : 0 < F 1 := sep 1 ⟨1,one,0,S.zero_mem,sub_zero _⟩
  have cmp (f g : C(Z,ℝ)) (hf : 0 ≤ f) (hg : g ∈ S) : F g ≤ F f := by
    by_contra! h
    let c := (F g-F f)/F 1
    have pc : 0 < c := div_pos (sub_pos.mpr h) pos₁
    have inc : f + c • (1 : C(Z,ℝ)) ∈ U := by
      intro x _
      change 0 < f x + c * 1
      rw [mul_one]
      exact add_pos_of_nonneg_of_pos (hf x) pc
    have p := sep (f+c • 1-g) ⟨_,inc,g,hg,rfl⟩
    rw [map_sub,map_add,map_smul,smul_eq_mul,show c*F 1 = F g-F f from div_mul_cancel₀ _ pos₁.ne'] at p
    linarith
  have pos (f : C(Z,ℝ)) (hf : 0 ≤ f) : 0 ≤ F f := by simpa using cmp f 0 hf S.zero_mem
  have vanish (g : C(Z,ℝ)) (hg : g ∈ S) : F g = 0 := by
    exact le_antisymm (by simpa using cmp 0 g le_rfl hg)
      (by simpa using cmp 0 (-g) le_rfl (S.neg_mem hg))
  let L : C_c(Z,ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun g => F g.toContinuousMap / F 1
    map_add' := by
      intro g h
      change F (g.toContinuousMap + h.toContinuousMap) / F 1 = _
      rw [map_add,add_div]
    map_smul' := by
      intro c g
      change F (c • g.toContinuousMap) / F 1 = c * (F g.toContinuousMap / F 1)
      rw [map_smul,smul_eq_mul,mul_div_assoc] }
  let Λ := PositiveLinearMap.mk₀ L (fun g hg => div_nonneg (pos g.toContinuousMap hg) pos₁.le)
  let μ := RealRMK.rieszMeasure Λ
  have rep (g : C(Z,ℝ)) : (∫ x, g x ∂μ) = F g / F 1 :=
    RealRMK.integral_rieszMeasure Λ ⟨g,HasCompactSupport.of_compactSpace g⟩
  refine ⟨μ,?_,?_⟩
  · apply isProbabilityMeasure_iff.mpr
    apply (ENNReal.toReal_eq_one_iff _).mp
    have unit : (∫ _ : Z, (1:ℝ) ∂μ) = 1 := (rep 1).trans (div_self pos₁.ne')
    simpa only [integral_const,smul_eq_mul,mul_one,measureReal_def] using unit
  · intro g hg
    rw [rep,vanish g hg,zero_div]

end Matheron.Boundary
