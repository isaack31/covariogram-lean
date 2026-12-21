import FubiniChords

/-! A weighted planar estimate. The error is measured in the integral
against the positive real density, so a pointwise trace bound is optional. -/
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "E" => EuclideanSpace ℝ (Fin 2)

def planeKernel (K : Set E) (n : E) (w : ℂ) (y : E) :=
  decay w (supportValue K 0 n - ⟪n,y⟫)

variable {K : Set E} {n : E} {w : ℂ}

theorem planeKernel_continuous (K : Set E) (n : E) (w : ℂ) :
    Continuous (planeKernel K n w) := by
  unfold planeKernel decay
  fun_prop

theorem planeKernel_integral (hK : Body K) (hn : ‖n‖ = 1) (w : ℂ) :
    (∫ y in K, planeKernel K n w y) = chordIntegral K n w :=
  chord_fubini hK hn (decay w) (by unfold decay; fun_prop)

theorem planeKernel_mass (hK : Body K) (hn : ‖n‖ = 1) (w : ℂ) :
    (∫ y in K, ‖planeKernel K n w y‖) = (chordIntegral K n w.re).re := by
  have int : IntegrableOn (planeKernel K n w.re) K := (planeKernel_continuous K n w.re).continuousOn.integrableOn_compact hK.compact
  rw [← planeKernel_integral hK hn]
  refine Eq.trans ?_ (show (∫ y in K, (planeKernel K n w.re y).re) =
    (∫ y in K, planeKernel K n w.re y).re from integral_re int)
  apply setIntegral_congr_fun hK.compact.measurableSet
  intro y _
  dsimp only [planeKernel]
  rw [norm_decay,decay_real,Complex.ofReal_re]

theorem weighted_chord_of_small (hK : Body K) (hn : ‖n‖ = 1)
    {q : E → ℂ} (int : IntegrableOn (fun y => q y * planeKernel K n w y) K)
    (small : ‖w‖^2 * (∫ y in K, ‖q y-1‖ * ‖planeKernel K n w y‖) <
      (w^2*chordIntegral K n w).re) :
    (∫ y in K, q y * planeKernel K n w y) ≠ 0 := by
  have base : IntegrableOn (planeKernel K n w) K :=
    (planeKernel_continuous K n w).continuousOn.integrableOn_compact hK.compact
  have bd := norm_integral_le_integral_norm
    (μ := volume.restrict K) (fun y => q y * planeKernel K n w y - planeKernel K n w y)
  rw [integral_sub int base,planeKernel_integral hK hn] at bd
  have eq (y : E) : ‖q y * planeKernel K n w y - planeKernel K n w y‖ =
      ‖q y-1‖ * ‖planeKernel K n w y‖ := by rw [← norm_mul,sub_mul,one_mul]
  simp_rw [eq] at bd
  have le := (le_abs_self _).trans (Complex.abs_re_le_norm (w^2*chordIntegral K n w))
  rw [norm_mul,norm_pow] at le
  intro zero
  rw [zero,zero_sub,norm_neg] at bd
  linarith only [small,le,mul_le_mul_of_nonneg_left bd (sq_nonneg ‖w‖)]

theorem weighted_chord_zero_free (hK : Body K) (hn : ‖n‖ = 1)
    (hz : LogRegion (normalWidth K n*w)) {q : E → ℂ}
    (int : IntegrableOn (fun y => q y * planeKernel K n w y) K)
    (small : 4*‖w‖^2 * (∫ y in K, ‖q y-1‖ * ‖planeKernel K n w y‖) <
      3*w.re^2 * (∫ y in K, ‖planeKernel K n w y‖)) :
    (∫ y in K, q y * planeKernel K n w y) ≠ 0 := by
  apply weighted_chord_of_small hK hn int
  rw [planeKernel_mass hK hn] at small
  linarith only [small,(log_chord_comparison hK hn hz).2]

theorem continuous_chord_zero_free (hK : Body K) (hn : ‖n‖ = 1)
    (hz : LogRegion (normalWidth K n*w)) {q : E → ℂ} (cq : ContinuousOn q K)
    {ε : ℝ} (small : 4*‖w‖^2*ε < 3*w.re^2) (close : ∀ y ∈ K, ‖q y-1‖ ≤ ε) :
    (∫ y in K, q y * planeKernel K n w y) ≠ 0 := by
  have c := (planeKernel_continuous K n w).continuousOn (s := K)
  have bd : (∫ y in K, ‖q y-1‖ * ‖planeKernel K n w y‖) ≤
      ∫ y in K, ε * ‖planeKernel K n w y‖ := setIntegral_mono_on
    (((cq.sub continuousOn_const).norm.mul c.norm).integrableOn_compact hK.compact)
    ((c.norm.integrableOn_compact hK.compact).const_mul ε) hK.compact.measurableSet
    (fun y hy => mul_le_mul_of_nonneg_right (close y hy) (norm_nonneg (planeKernel K n w y)))
  rw [integral_const_mul,planeKernel_mass hK hn] at bd
  apply weighted_chord_zero_free hK hn hz ((cq.mul c).integrableOn_compact hK.compact)
  rw [planeKernel_mass hK hn]
  linarith only [mul_le_mul_of_nonneg_left bd (sq_nonneg ‖w‖),
    mul_lt_mul_of_pos_right small (log_chord_comparison hK hn hz).1]

end Matheron.Contact
