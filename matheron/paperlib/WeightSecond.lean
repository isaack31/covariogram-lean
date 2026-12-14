import WeightFirst

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}
    {A B : C(E, ℝ)} {p q : E → E → ℝ}

namespace Weighted

/-- Weighted second differences. -/
theorem symmetric (hK : Body K) (hL : Body L)
    (h : ShiftFamily K A B p) (g : ShiftFamily L A (reflect B) q)
    (wgt : WeightIdentity K L p q) (x w : E) :
    (∫ y in K, Tilt (2 • x) y * (p w y - 1)^2) ≤
      ∫ z in L, (Tilt w z - Tilt (-w) z)^2 * q x z ^ 2 := by
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.compact.measure_lt_top.ne
  let u := 2 • x
  have sq (v : E) := tilt_sq hK (h.memLp v) u
  have li (v : E) : IntegrableOn (fun y => Tilt u y * p v y) K volume :=
    (tilt_memLp hK u).integrable_mul (h.memLp v)
  have c := (tilt_memLp hK u).integrable (by norm_num)
  have m : MemLp (fun y => p w y - 1) 2 (volume.restrict K) :=
    (h.memLp w).sub (memLp_const (1:ℝ))
  have b : (∫ y in K, Tilt u y * (p w y - 1)^2) ≤
      (∫ y in K, Tilt u y * p w y ^ 2) + (∫ y in K, Tilt u y * p (-w) y ^ 2) -
      2 * ((∫ y in K, Tilt u y * p w y) + (∫ y in K, Tilt u y * p (-w) y)) +
      2 * laplace K u := by
    have sa : IntegrableOn (fun y => Tilt u y * p w y ^ 2 + Tilt u y * p (-w) y ^ 2)
        K volume := (sq w).add (sq (-w))
    have la : IntegrableOn (fun y => Tilt u y * p w y + Tilt u y * p (-w) y)
        K volume := (li w).add (li (-w))
    have sub : IntegrableOn (fun y => (Tilt u y * p w y ^ 2 + Tilt u y * p (-w) y ^ 2)
        - 2 * (Tilt u y * p w y + Tilt u y * p (-w) y)) K volume := sa.sub (la.const_mul 2)
    rw [show laplace K u = ∫ y in K, Tilt u y from rfl, ← integral_add (sq w) (sq (-w)),
      ← integral_add (li w) (li (-w)), ← integral_const_mul, ← integral_const_mul,
      ← integral_sub sa (la.const_mul 2), ← integral_add sub (c.const_mul 2)]
    apply setIntegral_mono_on (tilt_sq hK m u) (sub.add (c.const_mul 2)) hK.compact.measurableSet
    intro y _
    have pos : 0 ≤ Tilt u y := (Real.exp_pos _).le
    dsimp only [Pi.add_apply,Pi.sub_apply]
    linarith only [mul_nonneg pos (sq_nonneg (p (-w) y - 1))]
  have pair := first hK h u w
  have step : (∫ y in K, Tilt u y * (p w y - 1)^2) ≤
      (∫ y in K, Tilt u y * p w y ^ 2) + (∫ y in K, Tilt u y * p (-w) y ^ 2) -
        2 * laplace K u := by linarith only [b,pair]
  unfold u at step
  rw [wgt, wgt, ← h.mass hK wgt] at step
  refine step.trans_eq ?_
  have sn (v : E) := tilt_sq hL (g.memLp x) (2 • v)
  have s : IntegrableOn (fun z => Tilt (2 • w) z * q x z ^ 2 + Tilt (2 • -w) z * q x z ^ 2)
      L volume := (sn w).add (sn (-w))
  rw [← integral_add (sn w) (sn (-w)), ← integral_const_mul,
    ← integral_sub s ((g.square x).const_mul 2)]
  apply integral_congr_ae
  filter_upwards with z
  have e : Tilt w z * Tilt (-w) z = 1 := by
    rw [Tilt,Tilt,← Real.exp_add,inner_neg_left,add_neg_cancel,Real.exp_zero]
  have t (v : E) : Tilt (2 • v) z = Tilt v z ^ 2 := by
    rw [Tilt,Tilt,two_smul,inner_add_left,Real.exp_add,pow_two]
  rw [t,t]
  linear_combination 2 * q x z ^ 2 * e

end Weighted

end Matheron
