import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Scalar majorant for the diagonal cosine transform of a concave profile.
The supporting slope is half the angle left before 2π, capped at 0.65. -/
open Real Set
noncomputable section
namespace Matheron.FourRays

private theorem cos_line_max {a b c K : ℝ} (ha : 0 ≤ a) (hb : b ≤ 2*π) (hc : 0 ≤ c)
    (cut : c ≤ sin a) (left : cos a+c*a ≤ K) (right : cos b+c*b ≤ K)
    {x : ℝ} (hx : x ∈ Icc a b) : cos x+c*x ≤ K := by
  let g (v : ℝ) := cos v+c*v
  have d (v : ℝ) : HasDerivAt g (-sin v+c) v := by
    exact (hasDerivAt_cos v).add (hasDerivAt_const_mul (x := v) c)
  have sec {s t : ℝ} (lt : s < t) := exists_hasDerivAt_eq_slope g (fun v => -sin v+c) lt
    (fun v _ => (d v).continuousAt.continuousWithinAt) (fun v _ => d v)
  by_contra! h
  have l : g a < g x := left.trans_lt h
  have r : g b < g x := right.trans_lt h
  have ax := hx.1.lt_of_ne (fun e => l.ne (congrArg g e))
  have xb := hx.2.lt_of_ne (fun e => r.ne (congrArg g e.symm))
  obtain ⟨u,hu,eu⟩ := sec ax
  obtain ⟨w,hw,ew⟩ := sec xb
  have su := div_pos (sub_pos.mpr l) (sub_pos.mpr ax)
  have sw := div_neg_of_neg_of_pos (sub_neg.mpr r) (sub_pos.mpr xb)
  rw [← eu] at su
  rw [← ew] at sw
  have wp : w ≤ π := by
    by_contra! h'
    have e := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h'.le)
      (by linarith only [hw.2,hb])
    rw [sin_sub_pi] at e
    linarith only [sw,e,hc]
  have mono {s t : ℝ} (p : 0 ≤ s) (h : s ≤ t) (q : t ≤ π/2) : sin s ≤ sin t := by
    rw [← cos_pi_div_two_sub s,← cos_pi_div_two_sub t]
    exact cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr q) (by linarith only [pi_pos,p])
      (sub_le_sub_left h _)
  rcases le_total u (π/2) with h'|h'
  · linarith only [su,cut,mono ha hu.1.le h']
  · have m := mono (sub_nonneg.mpr wp) (sub_le_sub_left (hu.2.trans hw.1).le π)
      (by linarith only [h'])
    rw [sin_pi_sub,sin_pi_sub] at m
    linarith only [su,sw,m]

private theorem choose_slope {z : ℝ} (p : 0 ≤ z) (q : z ≤ 1.6) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 0.65 ∧ c ≤ sin z ∧ 1 ≤ cos z + c*z := by
  have sb : z/2 ≤ sin z := by
    have sq := pow_le_pow_left₀ p q 2
    nlinarith only [p,sin_ge_sub_cube p,mul_le_mul_of_nonneg_left sq p]
  rcases le_total z 1.3 with h|h
  · exact ⟨z/2,by positivity,by linarith only [h],sb,by linarith only [one_sub_sq_div_two_le_cos (x := z)]⟩
  refine ⟨0.65,by norm_num,le_rfl,by linarith only [h,sb],?_⟩
  have u : π/2-z ≤ 0.271 := by linarith only [h,pi_lt_d4]
  have lo : π/2-z-0.01 ≤ sin (π/2-z) := by
    rcases le_total 0 (π/2-z) with pos|neg
    · linarith only [sin_ge_sub_cube pos,pow_le_pow_left₀ pos u 3]
    · have a := sin_le (neg_nonneg.mpr neg)
      rw [sin_neg] at a
      linarith only [a]
  rw [sin_pi_div_two_sub] at lo
  linarith only [lo,q,pi_gt_d4]

private theorem small_angle {v c : ℝ} (p : 0 ≤ v) (q : v ≤ 0.75) :
    cos v + c*v ≤ 1+0.54*c^2 := by
  have s : 0.485*v ≤ sin (v/2) := by
    have s := sin_ge_sub_cube (div_nonneg p zero_le_two)
    nlinarith only [s,p,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p q 2) p]
  have h := pow_le_pow_left₀ (by positivity) s 2
  have eq := cos_two_mul (v/2)
  rw [cos_sq',mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at eq
  have qv : cos v ≤ 1-0.47*v^2 := by linarith only [h,eq,sq_nonneg v]
  linarith only [qv,sq_nonneg c,sq_nonneg (0.94*v-c)]

private theorem endpoint {c : ℝ} (top : c ≤ 0.65) :
    cos 3.32+c*(2*π-3.32) ≤ 1 := by
  have bound := one_sub_sq_div_two_le_cos (x := 3.32-π)
  rw [cos_sub_pi] at bound
  have sq := pow_le_pow_left₀ (show 0 ≤ 3.32-π by linarith only [pi_lt_d4])
    (show 3.32-π ≤ 0.18 by linarith only [pi_gt_d2]) 2
  linarith only [bound,sq,mul_le_mul top (show 2*π-3.32 ≤ 2.964 by linarith only [pi_lt_d4])
    (by linarith only [pi_gt_d2]) (by norm_num)]

theorem tent_major {z x : ℝ} (lo : 4.69 ≤ z) (hi : z < 2*π) (scale : z*x = 3.32) :
    ∃ B : ℝ, 0 ≤ B ∧ z*sin z+B ≤ 0 ∧ ∀ a ∈ Icc (0:ℝ) 1,
      cos (z*a)-cos z ≤ B*((1-a)-2*(1-max x a)) := by
  have hz : 0 < z := by linarith only [lo]
  obtain ⟨c,hc,top,slope,bound⟩ := choose_slope (sub_nonneg.mpr hi.le)
    (by linarith only [lo,pi_lt_d4])
  rw [sin_two_pi_sub] at slope
  rw [cos_two_pi_sub] at bound
  refine ⟨z*c,mul_nonneg hz.le hc,by rw [← mul_add]; exact mul_nonpos_of_nonneg_of_nonpos hz.le (by linarith only [slope]),?_⟩
  have cut := endpoint top
  have front {v : ℝ} (pv : 0 ≤ v) (qv : v ≤ 3.32) :
      cos v+c*v ≤ cos z+c*(2*3.32-z) := by
    have lt : 0.54*c ≤ 2*3.32-2*π := by linarith only [pi_lt_d4,top]
    have m : 1+0.54*c^2 ≤ cos z+c*(2*3.32-z) := by
      linarith only [bound,mul_le_mul_of_nonneg_left lt hc]
    rcases le_total v 0.75 with h|h
    · exact (small_angle pv h).trans m
    apply cos_line_max (a := 0.75) (b := 3.32) (by norm_num) (by linarith only [pi_gt_d2])
      hc _ ((small_angle (by norm_num) le_rfl).trans m) _ ⟨h,qv⟩
    · linarith only [top,sin_ge_sub_cube (show (0:ℝ) ≤ 0.75 by norm_num)]
    · linarith only [bound,cut]
  have back {v : ℝ} (pv : 3.32 ≤ v) (qv : v ≤ z) : cos v-c*v ≤ cos z-c*z := by
    have h := cos_line_max (a := 2*π-z) (b := 2*π-3.32) (K := cos z+c*(2*π-z))
      (sub_nonneg.mpr hi.le) (by linarith) hc (by rwa [sin_two_pi_sub])
      (by rw [cos_two_pi_sub]) (by rw [cos_two_pi_sub]; exact cut.trans bound)
      (x := 2*π-v) ⟨sub_le_sub_left qv _,sub_le_sub_left pv _⟩
    rw [cos_two_pi_sub] at h
    linarith only [h]
  intro a ha
  have sc := congrArg (fun y : ℝ => c*y) scale
  rcases le_total a x with h|h
  · rw [max_eq_left h]
    have e := front (mul_nonneg hz.le ha.1) ((mul_le_mul_of_nonneg_left h hz.le).trans_eq scale)
    linarith only [e,sc]
  · rw [max_eq_right h]
    have e := back (scale.ge.trans (mul_le_mul_of_nonneg_left h hz.le))
      (mul_le_of_le_one_right hz.le ha.2)
    linarith only [e]

end Matheron.FourRays
