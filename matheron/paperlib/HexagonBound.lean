import ChordVolume
import Mathlib.Tactic.NormNum

namespace Matheron.Edge

/-- At the chord y = 1 of the hexagon in Section 8.9, the five-volumes
at y = 1/2, 1, 3/2 are at least 7/2, at most 21/5 and at least 4 after
normalizing the minimum section volume to one. The jump of the left
endpoint slope is one. The estimate contradicts `three_sections`. -/
theorem hexagon_bound {l w r A : ℝ} (nl : 0 ≤ l) (nr : 0 ≤ r)
    (lo : 7/2 ≤ l^5) (mid : w^5 ≤ 21/5) (hi : 4 ≤ r^5) (atom : 1 ≤ A) :
    5*w^4 * (2*w-l-r) < 2*A*(1/2) := by
  have left : 241/250*w < l := by
    apply lt_of_pow_lt_pow_left₀ 5 nl
    rw [mul_pow]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left mid (by norm_num))
      (lt_of_lt_of_le (by norm_num) lo)
  have right : 99/100*w < r := by
    apply lt_of_pow_lt_pow_left₀ 5 nr
    rw [mul_pow]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left mid (by norm_num))
      (lt_of_lt_of_le (by norm_num) hi)
  have diff : 2*w-l-r ≤ 23/500*w := by linarith
  have bound := mul_le_mul_of_nonneg_left diff (show 0 ≤ 5*w^4 by positivity)
  linarith only [bound, mid, atom]

end Matheron.Edge
