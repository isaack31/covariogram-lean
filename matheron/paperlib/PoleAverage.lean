import PolePotential
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-! Circular regularization of the projective pole measure, including
atoms on the averaging circle and a possible atom at infinity. -/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Matheron.Contact

def angleLaw : Measure ℝ :=
  (ENNReal.ofReal (2*Real.pi))⁻¹ • (volume.restrict (Ioc 0 (2*Real.pi)))

instance angleLaw_prob : IsProbabilityMeasure angleLaw := by
  constructor
  rw [angleLaw,smul_apply,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
    smul_eq_mul,ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top]

theorem angleLaw_avg (f : ℂ → ℝ) (z : ℂ) (r : ℝ) :
    (∫ θ, f (circleMap z r θ) ∂angleLaw) = Real.circleAverage f z r := by
  rw [angleLaw,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal (by positivity),
    Real.circleAverage,intervalIntegral.integral_of_le (by positivity)]

theorem pole_single (z : ℂ) {r : ℝ} (hr : 0 < r) (w : ℂ ⊕ Unit) :
    Integrable (fun θ => poleKernel (circleMap z r θ) 0 w) angleLaw ∧
    (∫ θ, poleKernel (circleMap z r θ) 0 w ∂angleLaw) = poleKernel z r w := by
  rcases w with w | w
  · let c := Real.log (Real.sqrt (1 + ‖w‖ ^ 2))
    have h := circleIntegrable_log_norm_sub_const (a := w) (c := z) r
    have h' : IntegrableOn (fun θ => Real.log ‖circleMap z r θ - w‖)
        (Ioc 0 (2*Real.pi)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp h
    have hi : Integrable (fun θ => Real.log ‖circleMap z r θ - w‖) angleLaw :=
      h'.smul_measure (ENNReal.inv_ne_top.mpr (by positivity))
    simp only [poleKernel,Sum.elim_inl,dist_eq_norm,max_eq_right (norm_nonneg _)]
    refine ⟨hi.sub (integrable_const c),?_⟩
    change (∫ θ, Real.log ‖circleMap z r θ - w‖ - c ∂angleLaw) = _
    rw [integral_sub hi (integrable_const c),integral_const,show angleLaw.real univ = 1 by simp [Measure.real],one_smul,
      angleLaw_avg (fun x => Real.log ‖x - w‖) z r,
      circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr.ne',
      Real.posLog_eq_log_max_one (by positivity),← Real.log_mul hr.ne' (by positivity),
      mul_max_of_nonneg _ _ hr.le,mul_one,← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]
  · simp [poleKernel]

private theorem pole_upper {z : ℂ} {r : ℝ} (hr : 0 < r) (θ : ℝ) (w : ℂ ⊕ Unit) :
    poleKernel (circleMap z r θ) 0 w ≤ Real.log (1 + r + ‖z‖) := by
  have nn : 0 ≤ Real.log (1 + r + ‖z‖) := Real.log_nonneg (by linarith [norm_nonneg z])
  rcases w with w | w
  · let h := Real.sqrt (1 + ‖w‖ ^ 2)
    have h1 : 1 ≤ h := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖w‖])
    have hw : ‖w‖ ≤ h := Real.le_sqrt_of_sq_le (by linarith)
    have hp := zero_lt_one.trans_le h1
    let y := circleMap z r θ
    change Real.log (max 0 (dist y w)) - Real.log h ≤ _
    rw [max_eq_right dist_nonneg]
    rcases (dist_nonneg : 0 ≤ dist y w).eq_or_lt with e|e
    · rw [← e,Real.log_zero]
      exact (sub_nonpos.mpr (Real.log_nonneg h1)).trans nn
    rw [← Real.log_div e.ne' hp.ne']
    apply Real.log_le_log (div_pos e hp)
    rw [div_le_iff₀ hp]
    have hy : dist y z = r := circleMap_mem_sphere z hr.le θ
    have zw : dist z w ≤ ‖z‖ + ‖w‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
    have m := le_mul_of_one_le_right (show 0 ≤ r + ‖z‖ by positivity) h1
    nlinarith only [dist_triangle y z w,hy,zw,m,hw]
  · exact nn

/-- Subtracting a uniform upper bound makes the absolute moment
computable by the one-pole formula before applying Fubini. -/
theorem poleKernel_fubini (ν : Measure (ℂ ⊕ Unit)) [IsFiniteMeasure ν] (z : ℂ)
    {r : ℝ} (hr : 0 < r) :
    (∀ᵐ θ ∂angleLaw, Integrable (poleKernel (circleMap z r θ) 0) ν) ∧
    Integrable (fun θ => ∫ w, poleKernel (circleMap z r θ) 0 w ∂ν) angleLaw ∧
    (∫ θ, ∫ w, poleKernel (circleMap z r θ) 0 w ∂ν ∂angleLaw) = ∫ w, poleKernel z r w ∂ν := by
  let F := fun (w : ℂ ⊕ Unit) (θ : ℝ) => poleKernel (circleMap z r θ) 0 w
  let B := Real.log (1 + r + ‖z‖)
  have mf : Measurable (Function.uncurry F) := by
    apply (MeasurableEquiv.sumProdDistrib ℂ Unit ℝ).symm.measurable_comp_iff.mp
    apply measurable_fun_sum
    · change Measurable (fun x : ℂ × ℝ => Real.log (max 0 (dist (circleMap z r x.2) x.1)) -
        Real.log (Real.sqrt (1 + ‖x.1‖ ^ 2)))
      have hc := (continuous_circleMap z r).measurable
      fun_prop
    · exact measurable_const
  have diff : Integrable (fun x => B - Function.uncurry F x) (ν.prod angleLaw) := by
    apply (integrable_prod_iff (show Measurable (fun x => B - Function.uncurry F x)
      from measurable_const.sub mf).aestronglyMeasurable).mpr
    constructor
    · exact Eventually.of_forall fun w => (integrable_const B).sub (pole_single z hr w).1
    · apply ((integrable_const B).sub (integrable_poleKernel ν z hr)).congr
      refine Eventually.of_forall fun w => ?_
      change B - poleKernel z r w = ∫ θ, ‖B - F w θ‖ ∂angleLaw
      have eq (θ : ℝ) : ‖B - F w θ‖ = B - F w θ :=
        Real.norm_of_nonneg (sub_nonneg.mpr (pole_upper (z := z) hr θ w))
      simp_rw [eq]
      rw [integral_sub (integrable_const B) (pole_single z hr w).1,integral_const,
        show angleLaw.real univ = 1 by simp [Measure.real],one_smul,(pole_single z hr w).2]
  have hi : Integrable (Function.uncurry F) (ν.prod angleLaw) := by
    apply ((integrable_const B).sub diff).congr
    exact Eventually.of_forall fun x => sub_sub_cancel B (Function.uncurry F x)
  exact ⟨hi.prod_left_ae,hi.integral_prod_right,(integral_integral_swap (f := F) hi).symm.trans
    (integral_congr_ae (Eventually.of_forall fun w => (pole_single z hr w).2))⟩

/-- A fixed circle misses every prescribed countable set almost surely. -/
theorem angleLaw_avoid (z : ℂ) {r : ℝ} (hr : 0 < r) {S : Set ℂ} (hs : S.Countable) :
    ∀ᵐ θ ∂angleLaw, circleMap z r θ ∉ S := by
  let I := Ioc (0:ℝ) (2*Real.pi)
  have inj : Set.InjOn (circleMap z r) I := by
    have hp : 0 ≤ 2*Real.pi := by positivity
    simpa only [uIoc_of_le hp] using
      (injOn_circleMap_of_abs_sub_le (a := 0) (b := 2*Real.pi) (c := z) hr.ne'
        (by rw [zero_sub,abs_neg,abs_of_nonneg hp]))
  have ct : (I ∩ (circleMap z r ⁻¹' S)).Countable :=
    Set.MapsTo.countable_of_injOn (f := circleMap z r) (fun _ hx => hx.2)
      (inj.mono inter_subset_left) hs
  unfold angleLaw
  apply Measure.ae_smul_measure
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [ct.ae_notMem volume] with θ hθ
  exact fun hI hS => hθ ⟨hI,hS⟩

def poleValue (ν : ℕ → Measure (ℂ ⊕ Unit)) (a : ℕ → ℝ) (z : ℂ) (k : ℕ) :=
  a k + ∫ w, poleKernel z 0 w ∂(ν k)

def regularSlope (ν : ℕ → Measure (ℂ ⊕ Unit)) (z : ℂ) : Prop :=
  ∀ k, Integrable (poleKernel z 0) (ν k) ∧ ∀ᵐ w ∂(ν k), w ≠ Sum.inl z

theorem circle_regular (ν : ℕ → Measure (ℂ ⊕ Unit)) (mass : ∀ k, ν k univ = (k : ℝ≥0∞))
    (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ θ ∂angleLaw, regularSlope ν (circleMap z r θ) := by
  have : NullSingletonClass (angleLaw.map (circleMap z r)) := by
    constructor
    intro w
    rw [Measure.map_apply (continuous_circleMap z r).measurable (measurableSet_singleton w)]
    exact measure_eq_zero_iff_ae_notMem.mpr (angleLaw_avoid z hr (countable_singleton w))
  have off := ae_of_ae_map (continuous_circleMap z r).measurable.aemeasurable
    (ae_avoid_poles (μ := angleLaw.map (circleMap z r)) ν mass)
  have good : ∀ᵐ θ ∂angleLaw, ∀ k, Integrable (poleKernel (circleMap z r θ) 0) (ν k) := by
    refine ae_all_iff.mpr fun k => ?_
    have : IsFiniteMeasure (ν k) := ⟨by rw [mass]; exact ENNReal.natCast_lt_top k⟩
    exact (poleKernel_fubini (ν k) z hr).1
  filter_upwards [off,good] with θ h i k
  exact ⟨i k,h k⟩

theorem mean_poleValue (ν : ℕ → Measure (ℂ ⊕ Unit)) (mass : ∀ k, ν k univ = (k : ℝ≥0∞))
    (a : ℕ → ℝ) {ε : ℝ} (he : 0 < ε) (z : ℂ) (n k : ℕ) :
    let γ := circleMap z (ε * Real.exp (-(n:ℝ)))
    Integrable (fun θ => poleValue ν a (γ θ) k) angleLaw ∧
    potential ν a ε z n k = ∫ θ, poleValue ν a (γ θ) k ∂angleLaw := by
  have : IsFiniteMeasure (ν k) := ⟨by rw [mass]; exact ENNReal.natCast_lt_top k⟩
  obtain ⟨_,i,e⟩ := poleKernel_fubini (ν k) z (mul_pos he (Real.exp_pos (-(n:ℝ))))
  refine ⟨(integrable_const _).add i,?_⟩
  dsimp only [poleValue,potential]
  rw [integral_add (integrable_const _) i,integral_const,
    show angleLaw.real univ = 1 by simp [Measure.real],one_smul,e]

end Matheron.Contact
