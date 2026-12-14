import Widths
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Filter MeasureTheory Set Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}

/-! Product identity before factorization. The change of variables below
uses the full Lebesgue covariogram, including shifts outside the difference body. -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The set of witness pairs (x,t) with x in the overlap at shift t. -/
private theorem Body.compact_graph (hK : Body K) :
    IsCompact {p : E × E | p.1 ∈ K ∧ p.1 - p.2 ∈ K} := by
  let g : E × E → E × E := fun p => (p.1, p.1 - p.2)
  have hc : Continuous g := continuous_fst.prodMk (continuous_fst.sub continuous_snd)
  have e : {p : E × E | p.1 ∈ K ∧ p.1 - p.2 ∈ K} = g '' (K ×ˢ K) := by
    ext ⟨x, t⟩
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨(x, x-t), ⟨hx, hy⟩, by simp [g]⟩
    · rintro ⟨⟨a,b⟩, ⟨ha,hb⟩, eq⟩
      obtain ⟨rfl, rfl⟩ : a = x ∧ a-b = t := Prod.mk.inj eq
      exact ⟨ha, by simpa using hb⟩
  rw [e]
  exact (hK.compact.prod hK.compact).image hc

/-- Integrating a multiplicative kernel against g_K factors into the two
integrals on K. This works over both real and complex scalars. -/
theorem Body.transform_product {𝕜 : Type} [RCLike 𝕜] (hK : Body K)
    (w : E → 𝕜) (hw : Continuous w)
    (mult : ∀ x y, w (x-y) = w x * w (-y)) :
    (∫ t, (covariogram K t).toReal • w t) =
      (∫ x in K, w x) * (∫ y in K, w (-y)) := by
  classical
  let T : Set (E × E) := {p | p.1 ∈ K ∧ p.1 - p.2 ∈ K}
  let f : E → E → 𝕜 := fun x t => T.indicator (fun p => w p.2) (x,t)
  have hi : Integrable (Function.uncurry f) (volume.prod volume) := by
    apply (integrable_indicator_iff hK.compact_graph.measurableSet).mpr
    exact (hw.comp continuous_snd).continuousOn.integrableOn_compact hK.compact_graph
  have slice (t : E) : (∫ x, f x t) = (covariogram K t).toReal • w t := by
    have e : (fun x => f x t) = (overlap K t).indicator (fun _ => w t) := by
      funext x
      by_cases h : x ∈ K ∧ x - t ∈ K <;> simp [f, T, overlap, h]
    rw [e, integral_indicator_const _ (hK.closedOverlap t).measurableSet]
    rfl
  let _ : (volume : Measure E).IsNegInvariant :=
    ⟨(LinearIsometryEquiv.neg ℝ (E := E)).measurePreserving.map_eq⟩
  have inner (x : E) : (∫ t, f x t) =
      K.indicator w x * (∫ y in K, w (-y)) := by
    rw [← integral_sub_left_eq_self (f x) volume x,
      ← integral_indicator hK.compact.measurableSet, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hx : x ∈ K <;> by_cases hy : y ∈ K <;>
      simp [f, T, indicator, hx, hy, mult]
  simp_rw [← slice]
  rw [← integral_integral_swap hi]
  simp_rw [inner]
  rw [integral_mul_const, integral_indicator hK.compact.measurableSet]

/-- Complex Fourier--Laplace transform with the plus sign in the exponent.
For purely imaginary parameters this restricts to the Fourier transform
after the usual change in sign convention. -/
def exponentialTransform (K : Set E) (z : E →L[ℝ] ℂ) : ℂ :=
  ∫ x in K, Complex.exp (z x)

/-- The entire product identity needed for the divisor decomposition. -/
theorem exponential_product_of_covariogram (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (z : E →L[ℝ] ℂ) :
    exponentialTransform K z * exponentialTransform K (-z) =
    exponentialTransform L z * exponentialTransform L (-z) := by
  let w := fun x => Complex.exp (z x)
  have hw : Continuous w := Complex.continuous_exp.comp z.continuous
  have mult (x y : E) : w (x-y) = w x * w (-y) := by
    simp [w, sub_eq_add_neg, Complex.exp_add]
  have k := hK.transform_product w hw mult
  have l := hL.transform_product w hw mult
  rw [eq] at k
  simpa [exponentialTransform, w] using k.symm.trans l

/-- Real Laplace transform used for the normalized potentials. -/
def laplace (K : Set E) (u : E) : ℝ := ∫ x in K, Real.exp ⟪u, x⟫

theorem laplace_product_of_covariogram (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (u : E) :
    laplace K u * laplace K (-u) = laplace L u * laplace L (-u) := by
  let w := fun x => Real.exp ⟪u, x⟫
  have hw : Continuous w := Real.continuous_exp.comp (innerSL ℝ u).continuous
  have mult (x y : E) : w (x-y) = w x * w (-y) := by
    simp [w, sub_eq_add_neg, inner_add_right, Real.exp_add]
  have k := hK.transform_product w hw mult
  have l := hL.transform_product w hw mult
  rw [eq] at k
  simpa only [laplace, w, inner_neg_left, inner_neg_right] using k.symm.trans l

end Matheron
