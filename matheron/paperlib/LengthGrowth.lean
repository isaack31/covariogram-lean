import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

/-! A fixed relative energy deficit forces exponential growth of the
truncated lengths, even with an additive error tending to zero. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact

theorem length_growth_obstruction {W e : ℕ → ℝ} {k : ℕ} {u v c C : ℝ}
    (hv : 0 < v) (hu : v < u) (hc : 0 < c)
    (lo : ∀ᶠ n in atTop, c ≤ W n)
    (hi : ∀ᶠ n in atTop, W n ≤ C * (n : ℝ)^k)
    (step : ∀ᶠ n in atTop, u * W n ≤ v * W (n+1) + e n)
    (he : Tendsto e atTop (𝓝 0)) : False := by
  obtain ⟨q,hq,hqu⟩ := exists_between ((one_lt_div hv).mpr hu)
  have pq := zero_lt_one.trans hq
  have gap := sub_pos.mpr ((lt_div_iff₀ hv).mp hqu)
  have inc : ∀ᶠ n in atTop, W n / q^n ≤ W (n+1) / q^(n+1) := by
    filter_upwards [lo,step,he.eventually (gt_mem_nhds (mul_pos gap hc))] with n hl hs small
    have aux : W n * q ≤ W (n+1) := by
      apply le_of_mul_le_mul_right _ hv
      linarith only [hs,small,mul_le_mul_of_nonneg_left hl gap.le]
    rw [pow_succ', ← div_div]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ pq).mpr aux) (pow_pos pq n).le
  obtain ⟨N,hN⟩ := eventually_atTop.1 (lo.and inc)
  have lower (n : ℕ) (hn : N ≤ n) : W N / q^N ≤ W n / q^n := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact ih.trans (hN n hn).2
  have pos := div_pos (hc.trans_le (hN N le_rfl).1) (pow_pos pq N)
  have lim : Tendsto (fun n : ℕ => C * (n : ℝ)^k / q^n) atTop (𝓝 0) := by
    simpa only [← mul_div_assoc,mul_zero] using
      (tendsto_pow_const_div_const_pow_of_one_lt k hq).const_mul C
  obtain ⟨n,hn,upper,small⟩ := ((eventually_ge_atTop N).and
    (hi.and (lim.eventually (gt_mem_nhds pos)))).exists
  exact small.not_ge ((lower n hn).trans (div_le_div_of_nonneg_right upper (pow_pos pq n).le))

end Matheron.Contact
