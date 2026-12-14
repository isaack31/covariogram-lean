import PlaneTransforms
import Mathlib.Analysis.Fourier.Inversion

open Set Filter MeasureTheory Metric
open scoped FourierTransform Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Fibre.Modes
abbrev Base := ℝ × ℝ
abbrev Test := Base →L[ℝ] ℂ

/-- The horizontal transform of a density on a bounded base. -/
def horizontal (D : Set Base) (g : Base → ℂ) (f : Test) :=
  ∫ x in D, Complex.exp (f x) * g x

variable {D : Set Base} {g : Base → ℂ}

theorem tilted_integrable (k : IsCompact D) (i : IntegrableOn g D) (f : Test) :
    IntegrableOn (fun x => Complex.exp (f x) * g x) D := by
  obtain ⟨C,h⟩ := k.exists_bound_of_continuousOn f.continuous.cexp.continuousOn
  exact Integrable.bdd_mul i f.continuous.cexp.aestronglyMeasurable
    ((ae_restrict_mem k.measurableSet).mono h)

private def ev (x : Base) : Test →L[ℂ] ℂ where
  toFun := fun f => f x
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  cont := continuous_id.clm_apply continuous_const

set_option maxHeartbeats 800000 in
theorem entire_horizontal (k : IsCompact D) (i : IntegrableOn g D) :
    AnalyticOnNhd ℂ (horizontal D g) univ := by
  let : FiniteDimensional ℂ Test := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  have ce : Continuous ev := (continuous_clm_apply (f := ev)).2 fun f => f.continuous
  let A (p : Test × Base) := Complex.exp (p.1 p.2) • ev p.2
  have ca : Continuous A :=
    (continuous_fst.clm_apply continuous_snd).cexp.smul (ce.comp continuous_snd)
  apply DifferentiableOn.analyticOnNhd_of_finiteDimensional _ isOpen_univ
  intro f _
  obtain ⟨C,h⟩ := ((isCompact_closedBall f 1).prod k).exists_bound_of_continuousOn (f := A) ca.continuousOn
  let F (z : Test) (x : Base) := Complex.exp (z x) * g x
  let G (z : Test) (x : Base) := g x • A (z,x)
  have diff (x) (z) : HasFDerivAt (fun w => F w x) (G z x) z :=
    ((ev x).hasFDerivAt.cexp).mul_const (g x)
  have meas : AEStronglyMeasurable (G f) (volume.restrict D) :=
    i.aestronglyMeasurable.smul (ca.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have bound : ∀ᵐ x ∂volume.restrict D, ∀ z ∈ closedBall f 1, ‖G z x‖ ≤ ‖g x‖ * C := by
    filter_upwards [ae_restrict_mem k.measurableSet] with x hx z hz
    apply ContinuousLinearMap.opNorm_le_bound
    · exact mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (h (z,x) ⟨hz,hx⟩))
    intro w
    change ‖g x * A (z,x) w‖ ≤ _
    rw [norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((A (z,x)).le_of_opNorm_le (h (z,x) ⟨hz,hx⟩) w)
      (norm_nonneg _)
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := G) (𝕜 := ℂ)
    (closedBall_mem_nhds f zero_lt_one) (Eventually.of_forall fun z =>
      (tilted_integrable k i z).aestronglyMeasurable) (tilted_integrable k i f) meas bound
    (Integrable.mul_const (Integrable.norm i) C)
    (Eventually.of_forall fun x z _ => diff x z)).differentiableAt.differentiableWithinAt

set_option maxHeartbeats 1200000 in
/-- Fourier inversion on the Hilbert copy of the base. Only continuity
at the point under consideration is required. -/
theorem density_zero (k : IsCompact D) (i : IntegrableOn g D)
    (zero : ∀ f, horizontal D g f = 0)
    {x : Base} (hx : x ∈ interior D) (cont : ContinuousAt g x) : g x = 0 := by
  let Y := WithLp 2 Base
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  let h (w : Y) := D.indicator g (e w)
  have pres := WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ ℝ
  have ih0 := pres.integrable_comp_of_integrable (i.integrable_indicator k.measurableSet)
  have ih : Integrable h := ih0
  have vanish : 𝓕 h = 0 := by
    funext ξ
    let f := (Liu.point ξ 0).comp e.symm.toContinuousLinearMap
    have z := zero f
    rw [horizontal,← integral_indicator k.measurableSet,← pres.integral_comp'] at z
    rw [Real.fourier_eq']
    refine Eq.trans (integral_congr_ae ?_) z
    filter_upwards with w
    change _ = D.indicator (fun y => Complex.exp (f y) * g y) (e w)
    have t : f (e w) = ↑(-2 * Real.pi * ⟪w,ξ⟫) * Complex.I := by
      change Liu.point ξ 0 (e.symm (e w)) = _
      rw [e.symm_apply_apply,Liu.point_apply,inner_zero_left,real_inner_comm ξ w]
      push_cast
      ring
    by_cases hw : e w ∈ D <;> simp [h,hw,t]
  have atX : ContinuousAt (D.indicator g) x := cont.congr
    ((isOpen_interior.eventually_mem hx).mono fun y hy =>
      (indicator_of_mem (interior_subset hy) g).symm)
  have c : ContinuousAt h (e.symm x) := ContinuousAt.comp
    (show ContinuousAt (D.indicator g) (e (e.symm x)) by rwa [e.apply_symm_apply])
    e.continuous.continuousAt
  have w := ih.fourierInv_fourier_eq (by rw [vanish];exact integrable_zero _ _ _) c
  rw [vanish] at w
  simpa [h,interior_subset hx,Real.fourierInv_eq'] using w.symm

end Matheron.Fibre.Modes
