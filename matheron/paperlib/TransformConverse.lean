import ExitTest
import DualFourier

open Set Metric MeasureTheory Filter
open scoped FourierTransform RealInnerProductSpace ComplexConjugate ENNReal
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}

namespace Exit

private theorem unit_integrable (hK : Body K) : Integrable (unit K) := by
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.compact.measure_lt_top.ne
  exact (indicator_mem hK (memLp_const (1:ℝ))).1

theorem unit_energy (hK : Body K) (a : E) :
    energy a (unit K) = 2 * (volume.real K - (covariogram K a).toReal) := by
  have sq : (fun x => jump a (unit K) x ^ 2) =
      fun x => unit K x + unit K (x-a) - 2 * unit (overlap K a) x := by
    funext x
    by_cases h : x ∈ K <;> by_cases i : x-a ∈ K <;>
      norm_num [jump,unit,overlap,h,i]
  have x := unit_integrable hK
  have y : Integrable (unit (overlap K a)) :=
    (unit_mem hK).integrable_mul
      ((unit_mem hK).comp_measurePreserving (measurePreserving_sub_right volume a)) |>.congr
        (by
          filter_upwards with u
          change unit K u * unit K (u-a) = unit (overlap K a) u
          by_cases h : u ∈ K <;> by_cases i : u-a ∈ K <;> simp [unit,overlap,h,i])
  have h1 : Integrable (fun z => unit K z + unit K (z-a)) := x.add (x.comp_sub_right a)
  have h2 : Integrable (fun z => 2 * unit (overlap K a) z) := y.const_mul (2:ℝ)
  rw [energy,sq,integral_sub h1 h2,
    integral_add x (x.comp_sub_right a),integral_sub_right_eq_self,integral_const_mul,
    unit,unit,integral_indicator_const _ hK.compact.measurableSet,
    integral_indicator_const _ (hK.closedOverlap a).measurableSet]
  simp only [smul_eq_mul,mul_one,measureReal_def,covariogram]
  ring

private theorem spectral (hK : Body K) (ξ : E) :
    𝓕 (fun x => (unit K x : ℂ)) ξ = exponentialTransform K (Liu.point ξ 0) := by
  rw [← Liu.transform_point hK]
  have h : (fun x => (unit K x : ℂ)) = tilted K (fun _ => 1) 0 := by
    funext x
    by_cases hx : x ∈ K <;> simp [tilted,unit,hx,Tilt]
  rw [h]

theorem fourier_conj (K : Set E) (ξ : E) :
    exponentialTransform K (Liu.point (-ξ) 0) = conj (exponentialTransform K (Liu.point ξ 0)) := by
  rw [Liu.point_bar,exponentialTransform,exponentialTransform,← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  rw [Liu.bar_apply,Complex.exp_conj]

theorem product_sq (K : Set E) (ξ : E) :
    let v := Liu.point ξ 0
    exponentialTransform K v * exponentialTransform K (-v) =
      (‖exponentialTransform K v‖ ^ 2 : ℝ) := by
  dsimp only
  rw [← Liu.point_reflect,neg_zero,fourier_conj,Complex.mul_conj',Complex.ofReal_pow]

end Exit

/-- Equal Fourier moduli suffice at every displacement by Plancherel
applied to translated differences of the two indicators. -/
theorem covariogram_of_fourier (hK : Body K) (hL : Body L)
    (norms : ∀ ξ, ‖exponentialTransform K (Liu.point ξ 0)‖ =
      ‖exponentialTransform L (Liu.point ξ 0)‖) : covariogram K = covariogram L := by
  have vol : volume.real K = volume.real L := by
    simpa [Liu.point_zero,exponentialTransform,Complex.real_smul,
      Real.norm_of_nonneg measureReal_nonneg] using norms 0
  funext a
  have e := Exit.energy_eq (Exit.unit_integrable hK) (Exit.unit_mem hK)
    (Exit.unit_integrable hL) (Exit.unit_mem hL)
    (fun ξ => by rw [Exit.spectral hK,Exit.spectral hL,norms]) a
  rw [Exit.unit_energy hK,Exit.unit_energy hL,vol] at e
  have fin {P : Set E} (h : Body P) : covariogram P a ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono (show overlap P a ⊆ P from fun _ hx => hx.1))
      h.compact.measure_lt_top)
  exact (ENNReal.toReal_eq_toReal_iff' (fin hK) (fin hL)).mp (by linarith)

theorem fourier_norm_of_product (h :
    ∀ v, exponentialTransform K v * exponentialTransform K (-v) =
      exponentialTransform L v * exponentialTransform L (-v)) (ξ : E) :
    ‖exponentialTransform K (Liu.point ξ 0)‖ = ‖exponentialTransform L (Liu.point ξ 0)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact Complex.ofReal_injective
    ((Exit.product_sq K ξ).symm.trans ((h _).trans (Exit.product_sq L ξ)))

/-- Recover equality at every displacement from the entire product identity
by applying Plancherel to translated differences of the two indicators. -/
theorem covariogram_iff_exponential_product (hK : Body K) (hL : Body L) :
    covariogram K = covariogram L ↔ ∀ v, exponentialTransform K v * exponentialTransform K (-v) =
      exponentialTransform L v * exponentialTransform L (-v) := by
  exact ⟨exponential_product_of_covariogram hK hL,fun eq =>
    covariogram_of_fourier hK hL (fourier_norm_of_product eq)⟩

end Matheron
