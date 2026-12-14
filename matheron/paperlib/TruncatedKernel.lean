import TangentProfiles

/-! Movement of the logarithmic kernel in (100). At the two times
the truncation radii are different, even for one and the same pole. -/
namespace Matheron.Contact

private theorem log_shift {a b d r : ℝ} (ha : 0 < a) (hr : 0 < r) (rb : r ≤ b)
    (hd : 0 ≤ d) (ab : a ≤ b + d) :
    Real.log a - Real.log b ≤ Real.log (1 + d / r) := by
  have hb := hr.trans_le rb
  rw [← Real.log_div ha.ne' hb.ne']
  apply Real.log_le_log (div_pos ha hb)
  calc
    a / b ≤ (b + d) / b := div_le_div_of_nonneg_right ab hb.le
    _ = 1 + d / b := by rw [add_div,div_self hb.ne']
    _ ≤ 1 + d / r := add_le_add le_rfl (div_le_div_of_nonneg_left hd hr rb)

variable {X : Type*} [PseudoMetricSpace X]

theorem kernel_move (x y w : X) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    |Real.log (max r (dist x w)) - Real.log (max s (dist y w))| ≤
      |Real.log r - Real.log s| + Real.log (1 + dist x y / min r s) := by
  have one (a b : X) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
      Real.log (max p (dist a w)) - Real.log (max q (dist b w)) ≤
        |Real.log p - Real.log q| + Real.log (1 + dist a b / min p q) := by
    have h := lt_min hp hq
    rcases le_total (dist a w) p with e | e
    · rw [max_eq_left e]
      have lo := Real.log_le_log hq (le_max_left q (dist b w))
      have pos : 0 ≤ Real.log (1 + dist a b / min p q) :=
        Real.log_nonneg (le_add_of_nonneg_right (div_nonneg dist_nonneg h.le))
      linarith only [lo,pos,le_abs_self (Real.log p - Real.log q)]
    · rw [max_eq_right e]
      refine (log_shift (hp.trans_le e) h ((min_le_right p q).trans
        (le_max_left q (dist b w))) (show 0 ≤ dist a b from dist_nonneg) ?_).trans
        (le_add_of_nonneg_left (abs_nonneg _))
      linarith only [dist_triangle a b w,le_max_right q (dist b w)]
  have rev := one y x hs hr
  rw [abs_sub_comm (Real.log s),dist_comm y x,min_comm s r] at rev
  exact abs_le.mpr ⟨by linarith only [rev],one x y hr hs⟩

theorem kernel_far (x y w : X) {r s R : ℝ} (hR : 0 < R)
    (hr : r ≤ R) (hs : s ≤ R) (near : dist x y ≤ R) (far : 2 * R ≤ dist x w) :
    |Real.log (max r (dist x w)) - Real.log (max s (dist y w))| ≤ dist x y / R := by
  have hx : R ≤ dist x w := by linarith
  have hy : R ≤ dist y w := by linarith [dist_triangle x y w]
  rw [max_eq_right (hr.trans hx),max_eq_right (hs.trans hy)]
  have hd : 0 ≤ dist x y := dist_nonneg
  have h := Real.log_le_sub_one_of_pos
    (show 0 < 1 + dist x y / R from add_pos_of_pos_of_nonneg one_pos (div_nonneg hd hR.le))
  have f := log_shift (hR.trans_le hx) hR hy hd
    (by linarith only [dist_triangle x y w])
  have g := log_shift (hR.trans_le hy) hR hx hd
    (by linarith only [dist_triangle y x w,dist_comm y x])
  exact abs_le.mpr ⟨by linarith only [g,h],by linarith only [f,h]⟩

theorem kernel_move_exp (x y w : X) {c : ℝ} (hc : 0 < c) (t u : ℝ) :
    |Real.log (max (c * Real.exp (-t)) (dist x w)) -
      Real.log (max (c * Real.exp (-u)) (dist y w))| ≤
      |t-u| + Real.log (1 + dist x y / min (c * Real.exp (-t)) (c * Real.exp (-u))) := by
  have h := kernel_move x y w (mul_pos hc (Real.exp_pos (-t))) (mul_pos hc (Real.exp_pos (-u)))
  rw [Real.log_mul hc.ne' (Real.exp_pos (-t)).ne',Real.log_mul hc.ne' (Real.exp_pos (-u)).ne',
    Real.log_exp,Real.log_exp,show Real.log c + -t - (Real.log c + -u) = u - t by linarith,
    abs_sub_comm u t] at h
  exact h

end Matheron.Contact
