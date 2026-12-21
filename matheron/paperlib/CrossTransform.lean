import Laplace
import Mathlib.Analysis.Convolution

/-! Equality of cross covariograms gives the product identity, with
the second body reflected in the convolution formula. -/
open Set MeasureTheory Filter
open scoped Pointwise RealInnerProductSpace Topology
noncomputable section
namespace Matheron.Spectrum

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A B C D : Set E}

def crossVolume (A B : Set E) (t : E) : ℝ := volume.real {x | x ∈ A ∧ x-t ∈ B}

theorem cross_product (a : Body A) (b : Body B) (z : E →L[ℝ] ℂ) :
    (∫ t, crossVolume A (-B) t • Complex.exp (z t)) =
      exponentialTransform A z * exponentialTransform B z := by
  let w (x : E) := Complex.exp (z x)
  have int {K : Set E} (k : Body K) : Integrable (K.indicator w) volume :=
    (integrable_indicator_iff k.compact.measurableSet).mpr
      ((Complex.continuous_exp.comp z.continuous).continuousOn.integrableOn_compact k.compact)
  let L := ContinuousLinearMap.mul ℝ ℂ
  have eq := integral_convolution (L := L) (int a) (int b)
  rw [integral_indicator a.compact.measurableSet,integral_indicator b.compact.measurableSet] at eq
  refine Eq.trans ?_ eq
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  let S := {x | x ∈ A ∧ x-t ∈ -B}
  have ms : MeasurableSet S := a.compact.measurableSet.inter
    (b.compact.neg.measurableSet.preimage (continuous_id.sub continuous_const).measurable)
  change volume.real S • w t = ∫ x, A.indicator w x * B.indicator w (t-x)
  rw [← integral_indicator_const _ ms]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have exp : w x * w (t-x) = w t := by
    unfold w
    rw [← Complex.exp_add,← map_add,add_sub_cancel]
  by_cases hx : x ∈ A <;> by_cases hy : t-x ∈ B <;>
    simp [S,indicator,hx,hy,exp]

/-- The sum of the two support functions is determined by the product
on the real axes. We take logarithms only at positive values. -/
theorem sum_support (a : Body A) (b : Body B) (c : Body C) (d : Body D)
    (prod : ∀ v, laplace A v * laplace B v = laplace C v * laplace D v) (u : E) :
    supportValue A 0 u + supportValue B 0 u = supportValue C 0 u + supportValue D 0 u := by
  refine tendsto_nhds_unique ((a.laplace_limit u).add (b.laplace_limit u))
    (((c.laplace_limit u).add (d.laplace_limit u)).congr (fun t => ?_))
  rw [← add_div,← add_div,← Real.log_mul (c.laplace_pos _).ne' (d.laplace_pos _).ne',
    ← Real.log_mul (a.laplace_pos _).ne' (b.laplace_pos _).ne',prod]

end Matheron.Spectrum
