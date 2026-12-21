import ExpChord

/-! Compare the oscillatory loss to the real transform, for every
frequency in the open right half-plane. -/
open MeasureTheory Set
noncomputable section
namespace Matheron.Contact

def chordRatio (z : ℂ) := 1 - |z.im|/(Real.exp z.re-1-z.re)

variable {z : ℂ}

private theorem from_loss {a X Z : ℝ} (px : 0 < z.re)
    (base : a*(1-(1+z.re)*Real.exp (-z.re)) ≤ X)
    (loss : X-Z ≤ a*Real.exp (-z.re)*|z.im|) : chordRatio z * X ≤ Z := by
  have p : 0 < Real.exp z.re-1-z.re := by linarith [Real.add_one_lt_exp px.ne']
  have eq : Real.exp z.re * Real.exp (-z.re) = 1 := by
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have h := mul_le_mul_of_nonneg_right loss p.le
  unfold chordRatio
  rw [sub_mul,one_mul,div_mul_eq_mul_div,sub_le_comm,le_div_iff₀ p]
  linarith only [h,mul_le_mul_of_nonneg_right base (abs_nonneg z.im),
    congrArg (fun r : ℝ => a*|z.im| * r) eq]

private theorem decay_cos (z : ℂ) (t : ℝ) :
    (decay z t).re = Real.exp (-(z.re*t))*Real.cos (z.im*t) := by
  simp [decay,Complex.exp_re,Complex.mul_re,Complex.mul_im,Real.cos_neg]

theorem affine_comparison (px : 0 < z.re) :
    chordRatio z * (unitTransform z.re (fun t => 1-t)).re ≤ (unitTransform z (fun t => 1-t)).re ∧
    chordRatio z * (unitTransform z.re (fun t => t)).re ≤ (unitTransform z (fun t => t)).re := by
  have pr : 0 < (z.re:ℂ).re := px
  rw [unit_reverse px,unit_linear px,unit_reverse pr,unit_linear pr,decay_real,mul_one]
  have im : (decay z 1).im = -(Real.exp (-z.re)*Real.sin z.im) := by
    simp [decay,Complex.exp_im,Real.sin_neg]
  simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.add_im,Complex.ofReal_re,
    Complex.one_re,Complex.one_im,Complex.ofReal_im,im,decay_cos,mul_one,mul_zero,
    zero_add,sub_zero]
  have ep := (Real.exp_pos (-z.re)).le
  constructor
  · apply from_loss (a := 1) px (by rw [one_mul]; exact real_reverse_lower px)
    have h := Real.abs_cos_sub_cos_le 0 z.im
    rw [Real.cos_zero,zero_sub,abs_neg] at h
    linarith only [mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) ep]
  · apply from_loss (a := 1) px (by simp)
    have b : z.im * Real.sin z.im ≤ |z.im| := (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
    linarith only [mul_le_mul_of_nonneg_left b ep,
      mul_le_mul_of_nonneg_left (Real.cos_le_one z.im) (mul_nonneg (by positivity : 0 ≤ 1+z.re) ep)]

private theorem gen_comparison (px : 0 < z.re) {a : ℝ} (pa : 0 ≤ a) (sa : a ≤ 1) :
    chordRatio z * ((1-a)+a*Real.exp (-z.re)-Real.exp (-(z.re*a))) ≤
      (1-a)+a*(decay z 1).re-(decay z a).re := by
  apply from_loss px (real_tent_lower px pa sa)
  rw [decay_cos,decay_cos,mul_one,mul_one]
  have le : a*Real.exp (-z.re) ≤ Real.exp (-(z.re*a)) := by
    refine (mul_le_of_le_one_left (Real.exp_pos _).le sa).trans ?_
    rw [Real.exp_le_exp]
    exact neg_le_neg (mul_le_of_le_one_right px.le sa)
  have h := (le_abs_self _).trans (Real.abs_cos_sub_cos_le (z.im*a) z.im)
  rw [show z.im*a-z.im = -(1-a)*z.im by ring,abs_mul,abs_neg,abs_of_nonneg (sub_nonneg.mpr sa)] at h
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg pa (Real.exp_pos (-z.re)).le),
    mul_le_mul_of_nonneg_right le (sub_nonneg.mpr (Real.cos_le_one (z.im*a)))]

theorem tent_re {s : ℝ} (ps : 0 ≤ s) (pz : 0 < z.re) :
    (unitTransform z (tent s)).re =
      (1+s)*((1-s/(1+s))+s/(1+s)*(decay z 1).re-(decay z (s/(1+s))).re) := by
  rw [unit_tent pz ps]
  simp only [Complex.sub_re,Complex.mul_re,Complex.add_re,Complex.one_re,Complex.ofReal_re,
    Complex.add_im,Complex.one_im,Complex.ofReal_im,add_zero,zero_mul,sub_zero]
  have id : (1+s)*(s/(1+s)) = s := mul_div_cancel₀ _ (by positivity)
  linear_combination (1-(decay z 1).re)*id

theorem tent_comparison (px : 0 < z.re) {s : ℝ} (ps : 0 ≤ s) :
    chordRatio z * (unitTransform z.re (tent s)).re ≤ (unitTransform z (tent s)).re := by
  have p : 0 < 1+s := by positivity
  have pr : 0 < (z.re:ℂ).re := px
  have h := gen_comparison px (show 0 ≤ s/(1+s) by positivity)
    ((div_le_one p).mpr (by linarith))
  rw [tent_re ps pr,tent_re ps px,decay_real,decay_real,mul_one,
    Complex.ofReal_re,Complex.ofReal_re,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h p.le

end Matheron.Contact
