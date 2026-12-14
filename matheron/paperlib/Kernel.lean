import Radial
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Matheron

/-- Exponential weighting of the depth s at radial parameter r.
The factor r is essential to preserve mass. -/
def depthKernel (g : ℝ → ℝ) (s : ℝ) :=
  ∫ r in (0 : ℝ)..1, g r * (r * Real.exp (-r * s))

private theorem depth_one (r : ℝ) (hr : 0 < r) :
    (∫ s in Ioi (0 : ℝ), r * Real.exp (-r * s)) = 1 := by
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hr)]
  simp [hr.ne']

theorem depth_mass {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ s in Ioi (0 : ℝ), depthKernel g s) = ∫ r in (0 : ℝ)..1, g r := by
  let F := fun r s : ℝ => g r * (r * Real.exp (-r * s))
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (uIoc (0 : ℝ) 1)).prod (volume.restrict (Ioi (0:ℝ)))) := by
    rw [uIoc_of_le zero_le_one]
    apply (integrable_prod_iff
      (show Continuous (Function.uncurry F) by unfold Function.uncurry F; fun_prop).aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hr.1) 0).const_mul r).const_mul (g r)
    · apply (hg.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have pos : 0 < r := hr.1
      change ‖g r‖ = ∫ s in Ioi 0, ‖g r * (r * Real.exp (-r * s))‖
      simp only [norm_mul, Real.norm_eq_abs, abs_of_pos pos, abs_of_pos (Real.exp_pos _)]
      rw [integral_const_mul, depth_one r pos, mul_one]
  unfold depthKernel
  rw [← intervalIntegral_integral_swap (f := F) hi, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  dsimp only [F]
  rw [integral_const_mul, depth_one r hr.1, mul_one]

theorem depth_cutoff (b : Cutoff) :
    (∫ s in Ioi (0 : ℝ), depthKernel b s) = mass b :=
  depth_mass b.continuous

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Integrating the directional depth average gives the radial average
appearing in the boundary tests, for each direction separately. -/
theorem depth_radial (D : C(E,E)) (b : Cutoff) (t : ℝ) (u : E) :
    (∫ s in Ioi (0 : ℝ), depthKernel (fun r => b r * ⟪D (t • (r • u)),u⟫) s) =
      radialMean D b t u :=
  depth_mass (b.continuous.mul ((D.continuous.comp
    (continuous_const.smul (continuous_id.smul continuous_const))).inner continuous_const))

end Matheron
