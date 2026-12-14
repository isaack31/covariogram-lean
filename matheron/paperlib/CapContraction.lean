import ShiftDistance

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}
    {A B : C(E, ℝ)} {p q : E → E → ℝ}

namespace Caps

/-- Contract the body about any one of its points. -/
theorem half (hK : Body K) {p : E} (hp : p ∈ K) {f : E → ℝ} (cf : Continuous f)
    (pos : ∀ x, 0 ≤ f x) :
    (∫ x in K, f ((2:ℝ)⁻¹ • (x+p))) ≤
      2 ^ Module.finrank ℝ E * ∫ x in K, f x := by
  let g := K.indicator f
  have ig : Integrable g := (integrable_indicator_iff hK.compact.measurableSet).mpr
    (cf.continuousOn.integrableOn_compact hK.compact)
  have i : Integrable (fun x => g ((2:ℝ)⁻¹ • x)) := ig.comp_smul (by norm_num)
  rw [← integral_indicator hK.compact.measurableSet,← integral_indicator hK.compact.measurableSet]
  have b : Integrable (K.indicator fun x => f ((2:ℝ)⁻¹ • (x+p))) :=
    (integrable_indicator_iff hK.compact.measurableSet).mpr
      ((cf.comp (continuous_const.smul (continuous_id.add continuous_const))).continuousOn.integrableOn_compact
        hK.compact)
  calc
    _ ≤ ∫ x, g ((2:ℝ)⁻¹ • (x+p)) := by
      apply integral_mono b (i.comp_add_right p)
      intro x
      by_cases hx : x ∈ K
      · have mem : (2:ℝ)⁻¹ • (x+p) ∈ K := by
          rw [smul_add]
          exact hK.convex hx hp (by norm_num) (by norm_num) (by norm_num)
        simp only [g,indicator_of_mem hx,indicator_of_mem mem,le_refl]
      · rw [indicator_of_notMem hx]
        exact indicator_nonneg (fun z _ => pos z) _
    _ = _ := by
      rw [integral_add_right_eq_self (μ := volume) (fun x => g ((2:ℝ)⁻¹ • x)) p,
        Measure.integral_comp_smul_of_nonneg _ g _ (hR := by norm_num)]
      simp only [inv_pow,inv_inv,smul_eq_mul,g]

def depth (hK : Body K) (u x : E) := hK.support 0 u - ⟪u,x⟫

def cap (hK : Body K) (u : E) (t : ℝ) := K ∩ {x | depth hK u x ≤ t}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem depth_nonneg (hK : Body K) (u : E) {x : E} (hx : x ∈ K) :
    0 ≤ depth hK u x := by
  have b := hK.le_support 0 u hx
  rw [sub_zero] at b
  exact sub_nonneg.mpr b

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem compact (hK : Body K) (u : E) (t : ℝ) : IsCompact (cap hK u t) :=
  hK.compact.inter_right (isClosed_le (continuous_const.sub (innerSL ℝ u).continuous) continuous_const)

def kernel (hK : Body K) (u : E) (s : ℝ) (x : E) := Real.exp (-s * depth hK u x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous (hK : Body K) (u : E) (s : ℝ) : Continuous (kernel hK u s) := by
  unfold kernel depth
  fun_prop

theorem doubling (hK : Body K) (u : E) (s : ℝ) :
    (∫ x in K, kernel hK u s x) ≤
      2 ^ Module.finrank ℝ E * ∫ x in K, kernel hK u (2*s) x := by
  obtain ⟨p,hp,e,_⟩ := hK.max_support 0 u
  rw [sub_zero] at e
  refine le_trans (le_of_eq ?_) (half hK hp (continuous hK u (2*s)) (fun _ => (Real.exp_pos _).le))
  apply integral_congr_ae
  filter_upwards with x
  unfold kernel depth
  rw [real_inner_smul_right,inner_add_right,show hK.support 0 u = ⟪u,p⟫ from e]
  congr 1; ring

end Caps

end Matheron
