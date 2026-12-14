import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Filter Real
open scoped ENNReal

namespace Matheron.Corner

/-- A fixed positive phase increment gives uniformly bounded cosine sums. -/
private theorem oscillation (v : ℝ) (n : ℕ) :
    2 * sin (π*v/2) * (∑ j ∈ Finset.range n, cos (j*π*v)) ≤ 2 := by
  let f (k : ℕ) := sin (k*π*v - π*v/2)
  have step (k : ℕ) : 2 * sin (π*v/2) * cos (k*π*v) = f (k+1) - f k := by
    dsimp [f]
    rw [Nat.cast_add, Nat.cast_one, show ((k:ℝ)+1)*π*v - π*v/2 = k*π*v + π*v/2 by ring,
      sin_add, sin_sub]
    ring
  rw [Finset.mul_sum]
  simp_rw [step]
  rw [Finset.sum_range_sub]
  dsimp [f]
  linarith [sin_le_one (n*π*v - π*v/2), neg_one_le_sin ((↑(0:ℕ):ℝ)*π*v - π*v/2)]

/-- No lower bound on the spacing is needed. A displacement of π from
the reference grid is allowed independently at each index. -/
theorem cosine_mean {r : ℕ → ℝ} (grid : ∀ j : ℕ, |r j - j*π| ≤ π)
    {v : ℝ} (hv : 0 < v) (hv' : π*v ≤ 1/4) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)*(1/2) ≤ ∑ j ∈ Finset.range n, (1-cos (r j*v)) := by
  have sp : 0 < sin (π*v/2) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_gt_three])
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / sin (π*v/2))
  filter_upwards [eventually_ge_atTop N] with n hn
  have large := (div_lt_iff₀ sp).mp (hN.trans_le (Nat.cast_le.mpr hn))
  have small : (∑ j ∈ Finset.range n, cos (j*π*v)) ≤ (n:ℝ)/4 := by
    apply le_of_mul_le_mul_left _ sp
    linarith [oscillation v n]
  have error (j : ℕ) : cos (r j*v) ≤ cos (j*π*v) + 1/4 := by
    have e := abs_cos_sub_cos_le (r j*v) (j*π*v)
    rw [← sub_mul, abs_mul, abs_of_pos hv] at e
    linarith [(abs_le.mp e).2, mul_le_mul_of_nonneg_right (grid j) hv.le]
  have h := Finset.sum_le_sum (s := Finset.range n) fun j _ => error j
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_range] at h
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_range]
  linarith

/-- A slope measure of infinite mass close to a regular contact forces
arbitrarily large common lower bounds for the two segment tests.
Take r 0 = 0 when the positive roots start at index one. -/
theorem cosine_escape {r : ℕ → ℝ} (grid : ∀ j : ℕ, |r j - j*π| ≤ π)
    (m : Measure ℝ) (mass : m Set.univ = ∞)
    (support : ∀ᵐ v ∂m, 0 < v ∧ π*v ≤ 1/4)
    {M : ℝ≥0∞} (finite : M ≠ ∞) :
    ∃ j, M < ∫⁻ v, ENNReal.ofReal (1-cos (r j*v)) ∂m := by
  let f (j : ℕ) (v : ℝ) := ENNReal.ofReal (1-cos (r j*v))
  let a (n : ℕ) (v : ℝ) := (n : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.range n, f j v
  have fm (j : ℕ) : Measurable (f j) :=
    (show Continuous (fun v : ℝ => 1 - cos (r j*v)) from
      continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id))).measurable.ennreal_ofReal
  have sm (n : ℕ) : Measurable (fun v => ∑ j ∈ Finset.range n, f j v) :=
    Finset.measurable_sum _ fun j _ => fm j
  have am (n : ℕ) : Measurable (a n) := measurable_const.mul (sm n)
  have scale (n : ℕ) (hn : 1 ≤ n) (c : ℝ≥0∞) :
      (n:ℝ≥0∞)⁻¹ * (n*c) = c := by
    have hn' : 0 < n := hn
    rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by simp), one_mul]
  have low : ∀ᵐ v ∂m, ENNReal.ofReal (1/2) ≤ liminf (fun n => a n v) atTop := by
    filter_upwards [support] with v hv
    refine le_liminf_of_le (h := ?_)
    filter_upwards [eventually_ge_atTop 1, cosine_mean grid hv.1 hv.2] with n hn h
    have e := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun j _ => sub_nonneg.mpr (cos_le_one _))] at e
    exact (scale n hn _).symm.le.trans (mul_le_mul_of_nonneg_left e bot_le)
  have high := (lintegral_mono_ae low).trans (lintegral_liminf_le am)
  rw [lintegral_const, mass, ENNReal.mul_top (by positivity)] at high
  by_contra! bounded
  have h : ∀ᶠ n in atTop, (∫⁻ v, a n v ∂m) ≤ M := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp only [a]
    rw [lintegral_const_mul _ (sm n), lintegral_finsetSum _ (fun j _ => fm j)]
    have b : (∑ j ∈ Finset.range n, ∫⁻ v, f j v ∂m) ≤ n*M := by
      simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_range] using
        (Finset.sum_le_sum (s := Finset.range n) fun j _ => bounded j)
    exact (mul_le_mul_of_nonneg_left b bot_le).trans (scale n hn M).le
  exact finite (top_unique (high.trans (liminf_le_of_frequently_le' h.frequently)))

end Matheron.Corner
