import AffineCos
import CosineBound

/-! A polygon inscribed in the disk controls the negative part of the
axial cosine integral. Only rational endpoint tests remain after each chord. -/
open Real MeasureTheory Set
noncomputable section
namespace Matheron.FourRays

def P6 (x : ℝ) := 1-x^2/2+x^4/24-x^6/720

private theorem cos_difference (a b : ℝ) :
    cos b - cos a ≤ P6 (a-3.1416)+(a-3.1416)^8/40320-P6 (b-3.1416)+0.00002 := by
  have shift (x : ℝ) : |cos (x-3.1416)+cos x| ≤ 0.00001 := by
    have e := abs_cos_sub_cos_le (x-3.1416) (x-π)
    rw [cos_sub_pi,sub_neg_eq_add] at e
    exact e.trans (abs_le.mpr ⟨by linarith only [pi_gt_d6],by linarith only [pi_lt_d6]⟩)
  unfold P6
  linarith only [(abs_le.mp (shift a)).1,(abs_le.mp (shift b)).2,
    (cosine_window (a-3.1416)).2,(cosine_window (b-3.1416)).1]

structure Axial (w : ℝ → ℝ) (t H W : ℝ) : Prop where
  integrable : Integrable (fun s => cos (t*s)*w s)
  nonneg : ∀ s, 0 ≤ w s
  disk : ∀ s u, s^2+u^2 ≤ 1 → u ≤ w s
  bound : ∀ s, w s ≤ W
  pos : 0 < t
  height : 1 ≤ H
  phase : t*H ≤ π+π/2

namespace Axial
variable {w : ℝ → ℝ} {t H W a y E : ℝ}

/-- The running upper bound includes the sine term at the current vertex. -/
def Tail (w : ℝ → ℝ) (t a y E : ℝ) : Prop :=
  t^2*(∫ s in a..1, cos (t*s)*w s) + t*sin (t*a)*y ≤ E

theorem start (w : ℝ → ℝ) (t : ℝ) : Tail w t 1 0 0 := by simp [Tail]

theorem step (h : Axial w t H W) (prev : Tail w t a y E) (b z m F : ℝ)
    (cert : b ≤ a ∧ a ≤ 1 ∧ 1.5708 ≤ t*b ∧ 0 ≤ m ∧ a^2+y^2 = 1 ∧
      2*(a-m*y) = (1+m^2)*(a-b) ∧ m*(a-b)+y = z ∧
      E + m*(P6 (t*a-3.1416)+(t*a-3.1416)^8/40320-P6 (t*b-3.1416)+0.00002) ≤ F) :
    Tail w t b z F := by
  obtain ⟨ab,one,q,m0,unit,slope,vertex,budget⟩ := cert
  have int (r s : ℝ) : IntervalIntegrable (fun u => cos (t*u)*w u) volume r s :=
    h.integrable.intervalIntegrable
  have c : Continuous (fun s => cos (t*s)*(-m*s+(m*a+y))) := by fun_prop
  have le : (∫ s in b..a, cos (t*s)*w s) ≤ ∫ s in b..a, cos (t*s)*(-m*s+(m*a+y)) := by
    refine intervalIntegral.integral_mono_on ab (int _ _) (c.intervalIntegrable _ _) ?_
    intro s hs
    have neg := cos_nonpos_of_pi_div_two_le_of_le
      (show π/2 ≤ t*s by
        linarith only [q,pi_lt_d6,mul_le_mul_of_nonneg_left hs.1 h.pos.le])
      ((mul_le_mul_of_nonneg_left (hs.2.trans (one.trans h.height)) h.pos.le).trans h.phase)
    apply mul_le_mul_of_nonpos_left _ neg
    apply h.disk
    have err := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1+m^2 by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.1) (sub_nonpos.mpr hs.2))
    have sc := congrArg (fun r : ℝ => (s-a)*r) slope
    linarith only [sc,err,unit]
  have est := mul_le_mul_of_nonneg_left le (sq_nonneg t)
  rw [affine_cos,show -m*a+(m*a+y) = y by ring,
    show -m*b+(m*a+y) = z by linarith only [vertex]] at est
  unfold Tail at prev ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals (int b a) (int a 1)]
  linarith only [est,prev,budget,mul_le_mul_of_nonneg_left (cos_difference (t*a) (t*b)) m0]

theorem finish (h : Axial w t H W) (last : Tail w t a y E)
    (cert : a ≤ 1 ∧ 1.5708 ≤ t*a ∧ 0 ≤ y ∧
      t*W+E ≤ t*y*(1-(t*a-1.570795)^2/2)) :
    (∫ s in Ioc (0:ℝ) H, cos (t*s)*w s) ≤ 0 := by
  obtain ⟨one,lo,py,ok⟩ := cert
  have pt := h.pos
  have qa : π/2/t ≤ a := (div_le_iff₀ pt).mpr (by linarith only [pi_lt_d6,lo])
  let q := π/2/t
  have q0 : 0 ≤ q := by unfold q; positivity
  have eq : t*q = π/2 := mul_div_cancel₀ _ pt.ne'
  let g (s : ℝ) := cos (t*s)*w s
  have int (r s : ℝ) : IntervalIntegrable g volume r s := h.integrable.intervalIntegrable
  have off {a b : ℝ} (qa : q ≤ a) (ab : a ≤ b) (bh : b ≤ H) : (∫ s in a..b, g s) ≤ 0 := by
    have zero : (∫ _s in a..b, (0:ℝ)) = 0 := by simp
    refine le_trans (intervalIntegral.integral_mono_on ab (int _ _) intervalIntegrable_const ?_) zero.le
    intro s hs
    have le := mul_le_mul_of_nonneg_left (qa.trans hs.1) pt.le
    rw [eq] at le
    exact mul_nonpos_of_nonpos_of_nonneg (cos_nonpos_of_pi_div_two_le_of_le le
      ((mul_le_mul_of_nonneg_left (hs.2.trans bh) pt.le).trans h.phase)) (h.nonneg s)
  have pos : t^2*(∫ s in (0:ℝ)..q, g s) ≤ t*W := by
    have c : Continuous (fun s => cos (t*s)*(0*s+W)) := by fun_prop
    have u : (∫ s in (0:ℝ)..q, g s) ≤ ∫ s in (0:ℝ)..q, cos (t*s)*(0*s+W) := by
      refine intervalIntegral.integral_mono_on q0 (int _ _) (c.intervalIntegrable _ _) ?_
      intro s hs
      rw [zero_mul,zero_add]
      exact mul_le_mul_of_nonneg_left (h.bound s) (cos_nonneg_of_mem_Icc
        ⟨(by linarith only [pi_pos,mul_nonneg pt.le hs.1]),
         (mul_le_mul_of_nonneg_left hs.2 pt.le).trans_eq eq⟩)
    have cmp := mul_le_mul_of_nonneg_left u (sq_nonneg t)
    rw [affine_cos] at cmp
    simpa [eq] using cmp
  have sine : 1-(t*a-1.570795)^2/2 ≤ sin (t*a) := by
    have b := pow_le_pow_left₀ (show 0 ≤ t*a-π/2 by linarith only [lo,pi_lt_d6])
      (show t*a-π/2 ≤ t*a-1.570795 by linarith only [pi_gt_d6]) 2
    have c := one_sub_sq_div_two_le_cos (x := t*a-π/2)
    rw [cos_sub_pi_div_two] at c
    linarith only [b,c]
  have ra := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (off le_rfl qa (one.trans h.height))
  have rb := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t)
    (off (qa.trans one) h.height le_rfl)
  rw [← intervalIntegral.integral_of_le (zero_le_one.trans h.height)]
  change (∫ s in (0:ℝ)..H, g s) ≤ 0
  rw [← intervalIntegral.integral_add_adjacent_intervals (int 0 1) (int 1 H),
    ← intervalIntegral.integral_add_adjacent_intervals (int 0 a) (int a 1),
    ← intervalIntegral.integral_add_adjacent_intervals (int 0 q) (int q a)]
  change t^2*(∫ s in a..1, g s) + t*sin (t*a)*y ≤ E at last
  apply nonpos_of_mul_nonpos_right _ (sq_pos_of_pos pt)
  linarith only [pos,ra,rb,last,ok,mul_le_mul_of_nonneg_left sine (mul_nonneg pt.le py)]

end Axial
end Matheron.FourRays
