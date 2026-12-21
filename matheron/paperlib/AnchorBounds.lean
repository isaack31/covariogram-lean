import BandControl

/-! Scale estimates for the comparison windows. The radius is half
the exclusion radius, as required by the near-pole test. -/
open Set
open scoped ENNReal
noncomputable section
namespace Matheron.Contact

theorem WindowBounds.of_anchor {ε : ℝ} {E : Set (ℂ × (ℂ ⊕ Unit))} {A B : ℝ≥0∞}
    {x y : ℂ} {t u d n a b C H V W : ℝ}
    (he : 0 < ε) (hd : 0 < d) (hc : 0 ≤ C) (hs : 0 ≤ a + W)
    (dt : |t-u| ≤ H) (lo : n - V ≤ min t u) (hi : max t u ≤ n + W)
    (xy : dist x y ≤ C * Real.exp (-n + a))
    (rad : 2 * ε * Real.exp V ≤ Real.exp b)
    (sep : 2 * C ≤ Real.exp (b-a))
    (near : ∀ w : ℂ, dist x w < Real.exp (-n+b) → (x,Sum.inl w) ∈ E)
    (cost : ENNReal.ofReal ((H + Real.log (1+C/ε) + a + W) / d) ≤ A)
    (far : ENNReal.ofReal (2*C * Real.exp (a-b) / d) ≤ B) :
    WindowBounds ε E A B x y t u d := by
  let R := Real.exp (-n+b) / 2
  have rp : 0 < R := by unfold R; positivity
  have big (s : ℝ) (h : n - V ≤ s) : radiusAt ε s ≤ R := by
    unfold radiusAt R
    have e := mul_le_mul_of_nonneg_right rad (Real.exp_pos (-n)).le
    rw [mul_assoc, ← Real.exp_add, ← Real.exp_add] at e
    have m := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (show -s ≤ V + -n by linarith)) he.le
    rw [add_comm b (-n)] at e
    linarith only [e,m]
  have close : dist x y ≤ R := by
    have e := mul_le_mul_of_nonneg_right sep (Real.exp_pos (-n+a)).le
    rw [← Real.exp_add, show b-a+(-n+a) = -n+b by ring] at e
    unfold R
    linarith only [e,xy]
  refine ⟨R,rp,big t (lo.trans (min_le_left _ _)),big u (lo.trans (min_le_right _ _)),
    close,fun w h => near w (by unfold R at h; linarith only [h]),?_,?_⟩
  · have low (s : ℝ) (h : s ≤ n+W) : ε * Real.exp (-(n+W)) ≤ radiusAt ε s :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg h)) he.le
    have bot := le_min (low t ((le_max_left _ _).trans hi))
      (low u ((le_max_right _ _).trans hi))
    have p := (mul_pos he (Real.exp_pos _)).trans_le bot
    have q : dist x y / min (radiusAt ε t) (radiusAt ε u) ≤ C/ε * Real.exp (a+W) := by
      rw [div_le_iff₀ p]
      refine xy.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left bot
        (show 0 ≤ C/ε * Real.exp (a+W) by positivity)))
      rw [show -n+a = (a+W) + -(n+W) by ring,Real.exp_add]
      field_simp
    have l := Real.log_le_log (show 0 < 1 + dist x y /
        min (radiusAt ε t) (radiusAt ε u) from add_pos_of_pos_of_nonneg one_pos
          (div_nonneg dist_nonneg p.le))
      (show 1 + dist x y / min (radiusAt ε t) (radiusAt ε u) ≤
        (1+C/ε) * Real.exp (a+W) by
          rw [add_mul,one_mul]; exact add_le_add (Real.one_le_exp_iff.mpr hs) q)
    rw [Real.log_mul (by positivity) (by positivity),Real.log_exp] at l
    exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (by linarith only [dt,l]) hd.le)).trans cost
  · refine (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hd.le)).trans far
    rw [div_le_iff₀ rp]
    refine xy.trans (le_of_eq ?_)
    unfold R
    rw [show -n+a = (a-b)+(-n+b) by ring,Real.exp_add]
    ring

end Matheron.Contact
