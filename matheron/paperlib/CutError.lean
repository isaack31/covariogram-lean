import ReflectedCut
import ZeroCounts

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate BigOperators
noncomputable section
namespace Matheron.Liu

open Complex

theorem reflected_error {b w : ℂ} {d : ℝ} (hb : ‖b‖ = 1) (hd : 0 < d) (hw : d ≤ ‖w‖) :
    |(b*w).re - cutoff b d w| ≤ d * (1 + 3 * Real.log (‖w‖/d)) := by
  have pos := hd.trans_le hw
  have L := Real.log_nonneg ((one_le_div hd).mpr hw)
  have bd : |(b*w).re| * (d/‖w‖)^2 ≤ d := by
    have e : |(b*w).re| ≤ ‖w‖ := by simpa [norm_mul, hb] using abs_re_le_norm (b*w)
    calc
      _ ≤ ‖w‖ * (d/‖w‖)^2 := by gcongr
      _ ≤ _ := by field_simp; exact hw
  rw [cutoff, ite_eq_left hw, reflectedWeight, show (b*w).re - _ =
    (b*w).re * (d/‖w‖)^2 - 3*d*Real.log (‖w‖/d) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, show |(d/‖w‖)^2| = (d/‖w‖)^2 from abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity : 0 ≤ 3*d*Real.log (‖w‖/d))]
  linarith

def weight (k : ℕ) (a : ℂ) := (a⁻¹)^k
def level (k : ℕ) (T : ℝ) := ((T^2)^k)⁻¹
def loss (k : ℕ) (B : ℝ) : ℝ := 1 + 3 * k * (B+1)

theorem weight_tail {k : ℕ} (hk : 2 ≤ k) {T : ℝ} (ht : 1 ≤ T)
    {a : ℂ} (ha : T^2 < ‖a‖) {b : ℂ} (hb : ‖b‖ = 1) :
    cutoff b (level k T) (weight k a) = 0 ∧
    |(b * weight k a).re - cutoff b (level k T) (weight k a)| ≤ 1 / ‖a‖^2 := by
  have t : 0 < T := by linarith
  have h : 0 < ‖a‖ := lt_trans (by positivity) ha
  have e : ‖weight k a‖ = (‖a‖^k)⁻¹ := by simp [weight]
  have lt : ‖weight k a‖ < level k T := by
    rw [e, level]
    exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr
      (pow_lt_pow_left₀ ha (sq_nonneg T) (by omega))
  rw [cutoff, ite_eq_right (not_le.mpr lt), sub_zero]
  refine ⟨rfl, (abs_re_le_norm _).trans ?_⟩
  rw [norm_mul, hb, one_mul, e, one_div]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (pow_le_pow_right₀ (by nlinarith) hk)

theorem weight_inner {k : ℕ} (hk : 2 ≤ k) {T B : ℝ} (ht : 1 ≤ T)
    {a : ℂ} (ha : ‖a‖ ≤ T^2) (hz : a ≠ 0) (lo : 1 ≤ B*‖a‖)
    {b : ℂ} (hb : ‖b‖ = 1) :
    |(b * weight k a).re - cutoff b (level k T) (weight k a)| ≤ loss k B / T^3 := by
  have t : 0 < T := by linarith
  have h := norm_pos_iff.mpr hz
  have bp : 0 < B := pos_of_mul_pos_left (by linarith : 0 < B*‖a‖) h.le
  have e : ‖weight k a‖ = (‖a‖^k)⁻¹ := by simp [weight]
  have hw : level k T ≤ ‖weight k a‖ := by
    rw [e, level]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_left₀ h.le ha _)
  have bd : Real.log (‖weight k a‖ / level k T) ≤ k * ((B+1)*T) := by
    rw [e,level, inv_div_inv, ← div_pow, Real.log_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have aux : T^2/‖a‖ ≤ B*T*T := by
      rw [div_le_iff₀ h]
      nlinarith only [mul_le_mul_of_nonneg_right lo (sq_nonneg T)]
    refine (Real.log_le_log (by positivity) aux).trans ?_
    rw [Real.log_mul (by positivity) t.ne']
    linarith [Real.log_le_sub_one_of_pos (mul_pos bp t), Real.log_le_sub_one_of_pos t]
  have hp : 0 < level k T := by unfold level; positivity
  refine (reflected_error hb hp hw).trans ?_
  calc
    _ ≤ level k T * (loss k B * T) := by
      apply mul_le_mul_of_nonneg_left _ hp.le
      unfold loss
      linarith
    _ ≤ ((T^2)^2)⁻¹ * (loss k B * T) := by
      apply mul_le_mul_of_nonneg_right _ (by unfold loss; positivity)
      exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
        (pow_le_pow_right₀ (by nlinarith) hk)
    _ = _ := by field_simp

end Matheron.Liu
