import RelativeTents

/-! All unit-interval generators have a common real-part estimate. -/
open MeasureTheory Set Filter
noncomputable section
namespace Matheron.Contact

variable {z : ℂ}

theorem LogRegion.real (hz : LogRegion z) : LogRegion (z.re:ℂ) := by
  refine ⟨hz.1,le_trans (add_le_add_right (Real.log_le_log (by positivity) ?_) _) hz.2⟩
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (add_le_add_right z.abs_re_le_norm _) (by norm_num)

private theorem LogRegion.size (hz : LogRegion z) : 8*(1+‖z‖) ≤ Real.exp z.re := by
  have two : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have e := Real.exp_le_exp.mpr hz.2
  rw [Real.exp_add,Real.exp_log (by positivity)] at e
  linarith only [e,mul_le_mul_of_nonneg_right two (by positivity : 0 ≤ 4*(1+‖z‖))]

theorem LogRegion.ratio (hz : LogRegion z) : 3/4 ≤ chordRatio z := by
  have p := hz.pos
  have h : 0 < Real.exp z.re - 1 - z.re := by linarith [Real.add_one_lt_exp p.ne']
  rw [chordRatio,le_sub_comm,div_le_iff₀ h]
  linarith only [hz.size,z.abs_im_le_norm,(le_abs_self z.re).trans z.abs_re_le_norm,norm_nonneg z]

private theorem LogRegion.base (hz : LogRegion z) :
    3/4 ≤ 1-(1+z.re)*Real.exp (-z.re) := by
  have e := mul_le_mul_of_nonneg_right hz.size (Real.exp_pos (-z.re)).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at e
  linarith only [e,mul_le_mul_of_nonneg_right ((le_abs_self z.re).trans z.abs_re_le_norm)
    (Real.exp_pos (-z.re)).le]

private theorem LogRegion.transfer (hz : LogRegion z) {X Z m : ℝ} (pm : 0 ≤ m)
    (base : 3*m ≤ 8*X) (cmp : chordRatio z*X ≤ Z) :
    m ≤ 2*z.re*Z ∧ 3*X ≤ 4*Z := by
  have h : 3*X ≤ 4*Z := by
    linarith only [cmp,mul_le_mul_of_nonneg_right hz.ratio (show 0 ≤ X by linarith)]
  have pz : 0 ≤ Z := by linarith
  exact ⟨by linarith only [h,base,pm,mul_le_mul_of_nonneg_right hz.1 pz],h⟩

theorem LogRegion.affine (hz : LogRegion z) :
    (1 ≤ 2*z.re*(unitTransform z (fun t => 1-t)).re ∧
     1 ≤ 2*z.re*(unitTransform z (fun t => t)).re) ∧
    (3*(unitTransform z.re (fun t => 1-t)).re ≤ 4*(unitTransform z (fun t => 1-t)).re ∧
     3*(unitTransform z.re (fun t => t)).re ≤ 4*(unitTransform z (fun t => t)).re) := by
  obtain ⟨ha,hb⟩ := affine_comparison hz.pos
  have a := hz.transfer (by norm_num : (0:ℝ) ≤ 1) (by
    rw [unit_reverse hz.real.pos,decay_real,mul_one z.re,Complex.add_re,Complex.sub_re,
      Complex.ofReal_re,Complex.one_re,Complex.ofReal_re]
    linarith only [hz.base,real_reverse_lower hz.pos]) ha
  have b := hz.transfer (by norm_num : (0:ℝ) ≤ 1) (by
    rw [unit_linear hz.real.pos,decay_real,mul_one z.re]
    simp only [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.add_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero]
    linarith only [hz.base]) hb
  exact ⟨⟨a.1,b.1⟩,a.2,b.2⟩

theorem LogRegion.tent_bound (hz : LogRegion z) {a : ℝ} (pa : 0 ≤ a) (sa : a ≤ 1) :
    3*min a (1-a) ≤ 8*((1-a)+a*Real.exp (-z.re)-Real.exp (-(z.re*a))) := by
  have b := mul_le_mul_of_nonneg_left hz.base (mul_nonneg pa (sub_nonneg.mpr sa))
  have h := real_tent_lower hz.pos pa sa
  rcases le_total a (1-a) with e | e
  · rw [min_eq_left e]
    linarith only [b,h,mul_le_mul_of_nonneg_left e pa]
  · rw [min_eq_right e]
    linarith only [b,h,mul_le_mul_of_nonneg_right e (sub_nonneg.mpr sa)]

theorem LogRegion.tent (hz : LogRegion z) {s : ℝ} (ps : 0 ≤ s) :
    min 1 s ≤ 2*z.re*(unitTransform z (tent s)).re ∧
    3*(unitTransform z.re (tent s)).re ≤ 4*(unitTransform z (tent s)).re := by
  let a := s/(1+s)
  have p : 0 < 1+s := by positivity
  have pa : 0 ≤ a := by unfold a; positivity
  have sa : a ≤ 1 := (div_le_one p).mpr (by linarith)
  have id : (1+s)*a = s := mul_div_cancel₀ _ p.ne'
  have eq : (1+s)*min a (1-a) = min 1 s := by
    rw [mul_min_of_nonneg _ _ p.le,id,mul_sub,mul_one,id,add_sub_cancel_right,min_comm]
  apply hz.transfer (le_min zero_le_one ps) _ (tent_comparison hz.pos ps)
  rw [tent_re ps hz.real.pos,decay_real,decay_real,mul_one,Complex.ofReal_re,Complex.ofReal_re]
  linarith only [eq,mul_le_mul_of_nonneg_left (hz.tent_bound pa sa) p.le]

end Matheron.Contact
