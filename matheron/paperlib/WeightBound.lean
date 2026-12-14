import WeightSecond
import ShiftBounds

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}
    {A B : C(E, ℝ)} {p q : E → E → ℝ}

namespace Weighted

/-- The constant is independent of the tilt, including tilts diverging
towards the boundary. Its numerical value is immaterial for cap estimates. -/
theorem uniform (hK : Body K) (hL : Body L)
    (h : ShiftFamily K A B p) (g : ShiftFamily L A (reflect B) q)
    (wgt : WeightIdentity K L p q) (v : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ u : E,
      (∫ y in K, Tilt u y * increment p v t y ^ 2) ≤ C * laplace K u := by
  obtain ⟨R,b⟩ := tilt_bound hL v
  obtain ⟨S,c⟩ := tilt_bound hL (-v)
  refine ⟨(R+S)^2,sq_nonneg _,?_⟩
  filter_upwards [b,c,self_mem_nhdsWithin] with t ht he pos
  change 0 < t at pos
  intro u
  let x := (2:ℝ)⁻¹ • u
  have du : u = 2 • x := by norm_num [x, two_smul, ← add_smul]
  rw [du]
  let w := t • v
  calc
    _ = t⁻¹ ^ 2 * ∫ y in K, Tilt (2 • x) y * (p w y - 1)^2 := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      unfold increment w
      ring
    _ ≤ t⁻¹ ^ 2 * ∫ z in L, (Tilt w z - Tilt (-w) z)^2 * q x z ^ 2 :=
      mul_le_mul_of_nonneg_left (symmetric hK hL h g wgt x w) (sq_nonneg _)
    _ ≤ _ := by
      rw [← h.mass hK wgt, ← integral_const_mul, ← integral_const_mul]
      have m := (tilt_mul hL (g.memLp x) w).sub (tilt_mul hL (g.memLp x) (-w))
      have i : IntegrableOn (fun z => (Tilt w z - Tilt (-w) z)^2 * q x z ^ 2) L volume := by
        simpa only [IntegrableOn,Pi.sub_apply,← sub_mul,mul_pow] using
          (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mp m
      apply setIntegral_mono_on (i.const_mul _) ((g.square x).const_mul _) hL.compact.measurableSet
      intro z hz
      have l : ‖t⁻¹ * (Tilt w z - Tilt (-w) z)‖ ≤ R+S := by
        have eq : t⁻¹ * (Tilt w z - Tilt (-w) z) =
            increment Tilt v t z - increment Tilt (-v) t z := by
          unfold increment w
          rw [smul_neg]
          ring
        rw [eq]
        exact (norm_sub_le _ _).trans (add_le_add (ht z hz) (he z hz))
      rw [← mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq.mpr (l.trans (le_abs_self _))) (sq_nonneg _)

end Weighted

end Matheron
