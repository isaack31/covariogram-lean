import Spectral

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}
    {A B : C(E, ℝ)} {p q : E → E → ℝ}

theorem tilt_memLp (hK : Body K) (x : E) :
    MemLp (Tilt x) 2 (volume.restrict K) := by
  have ct : Continuous (Tilt x) := Real.continuous_exp.comp (innerSL ℝ x).continuous
  exact (memLp_two_iff_integrable_sq ct.aestronglyMeasurable).mpr
    ((ct.pow 2).continuousOn.integrableOn_compact hK.compact)

theorem ShiftFamily.memLp (h : ShiftFamily K A B p) (w : E) :
    MemLp (p w) 2 (volume.restrict K) := by
  have eq := h.first 0 w
  simp only [Tilt, inner_zero_left, Real.exp_zero, one_mul] at eq
  have hi : IntegrableOn (p w) K volume :=
    Integrable.of_integral_ne_zero (by rw [eq]; exact Real.exp_ne_zero _)
  exact (memLp_two_iff_integrable_sq hi.1).mpr (h.square w)

private theorem dist_expand (hK : Body K) {f : E → ℝ}
    (hf : MemLp f 2 (volume.restrict K)) :
    (∫ x in K, (f x - 1)^2) =
      (∫ x in K, f x ^ 2) - 2 * (∫ x in K, f x) + laplace K 0 := by
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.compact.measure_lt_top.ne
  have hi := hf.integrable (by norm_num)
  have hs := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hh : Integrable (fun x => f x ^ 2 - 2 * f x) (volume.restrict K) := hs.sub (hi.const_mul 2)
  simp only [laplace,inner_zero_left,Real.exp_zero]
  rw [← integral_const_mul, ← integral_sub hs (hi.const_mul 2),
    ← integral_add hh (integrable_const 1)]
  apply integral_congr_ae
  filter_upwards with x
  ring

/-- The norm of the inverse increment is given by an ordinary exponential
increment on the other body, with no derivative of the inverse assumed. -/
theorem ShiftFamily.distance (hK : Body K) (hL : Body L)
    (h : ShiftFamily K A B p) (g : ShiftFamily L A (reflect B) q)
    (wgt : WeightIdentity K L p q) (w : E) :
    (∫ x in K, (p w x - 1)^2) = ∫ y in L, (Tilt w y - 1)^2 := by
  have hi := h.first 0 w
  simp only [Tilt,inner_zero_left,Real.exp_zero,one_mul,zero_add,zero_sub] at hi
  have e : (∫ x in K, p w x) = laplace L w := hi.trans (g.laplace_eq hL w).symm
  have z : laplace K 0 = laplace L 0 := by
    rw [h.laplace_eq hK, g.laplace_eq hL, reflect_apply, neg_zero]
  have s : (∫ y in L, Tilt w y ^ 2) = laplace L (2 • w) := by
    simp only [laplace, Tilt, two_smul, inner_add_left, Real.exp_add, pow_two]
  rw [dist_expand hK (h.memLp w), dist_expand hL (tilt_memLp hL w), s,
    g.mass hL wgt.symm w, z, e]
  rfl

end Matheron
