import SupportPlane
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A pointwise estimate for the difference of the two oscillatory
integrands. The error vanishes at both endpoints of the increment. -/
open Set Real
noncomputable section
namespace Matheron.Profile

def spread (r x : ℝ) :=
  min (1 - cos (r*(1-x))) (1 - cos (r*(1+x)))

def increment (r δ x y : ℝ) :=
  sin r * (cos (r*(x+y)) - cos (r*(1+δ))) -
    sin (r*(1+δ)) * (cos (r*x) - cos r)

theorem spread_nonneg (r x : ℝ) : 0 ≤ spread r x :=
  le_min (sub_nonneg.mpr (cos_le_one _)) (sub_nonneg.mpr (cos_le_one _))

private theorem rise {d u : ℝ} (hd : d ≤ 1) (hu : |u| ≤ d) :
    (d-u)/2 ≤ sin d - sin u := by
  rcases ((le_abs_self u).trans hu).eq_or_lt with h|h
  · simp [h]
  obtain ⟨x,hx,eq⟩ := exists_hasDerivAt_eq_slope sin cos h continuous_sin.continuousOn
    (fun z _ => hasDerivAt_sin z)
  have left : -1 ≤ x := by linarith only [hd,(abs_le.mp hu).1,hx.1]
  have right := hx.2.le.trans hd
  have lower : 1/2 ≤ cos x := by
    nlinarith only [one_sub_sq_div_two_le_cos (x := x),
      mul_nonneg (sub_nonneg.mpr left) (sub_nonneg.mpr right)]
  rw [eq,le_div_iff₀ (sub_pos.mpr h)] at lower
  linarith only [lower]

private theorem cosine_error {d β : ℝ} (hb : |β| ≤ d) :
    |cos β - cos d| ≤ d*(d-|β|) := by
  rw [← cos_abs β,abs_sub_comm]
  rcases hb.eq_or_lt with h|h
  · simp [h]
  obtain ⟨x,hx,eq⟩ := exists_hasDerivAt_eq_slope cos (fun z => -sin z) h
    continuous_cos.continuousOn (fun z _ => hasDerivAt_cos z)
  have nx := (abs_nonneg β).trans hx.1.le
  have bd : |sin x| ≤ d := abs_sin_le_abs.trans ((abs_of_nonneg nx).trans_le hx.2.le)
  rw [← (eq_div_iff (sub_ne_zero.mpr h.ne')).mp eq,abs_mul,abs_neg,
    abs_of_pos (sub_pos.mpr h)]
  exact mul_le_mul_of_nonneg_right bd (sub_pos.mpr h).le

private theorem angular_bound (r α : ℝ) {d β : ℝ} (hb : |β| ≤ d)
    (small : d ≤ (1-|cos r|)/4) :
    ((d+β)*(1-cos (r-α)) + (d-β)*(1-cos (r+α)))/8 ≤
      sin r * (cos (α+β) - cos (r+d)) - sin (r+d) * (cos α - cos r) := by
  let A := 1-cos (r-α)
  let B := 1-cos (r+α)
  have na : 0 ≤ A := sub_nonneg.mpr (cos_le_one _)
  have nb : 0 ≤ B := sub_nonneg.mpr (cos_le_one _)
  have identity :
      sin r * (cos (α+β) - cos (r+d)) - sin (r+d) * (cos α - cos r) =
        ((sin d+sin β)*A + (sin d-sin β)*B)/2 + sin r*cos α*(cos β-cos d) := by
    unfold A B
    rw [cos_add α β,cos_add r d,sin_add,cos_sub,cos_add r α]
    linear_combination sin d * sin_sq_add_cos_sq r
  have size : 8*d ≤ A+B := by
    have h : cos r*cos α ≤ |cos r| := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
    unfold A B
    rw [cos_sub,cos_add]
    linarith only [small,h]
  have padding : 8*d*(d-|β|) ≤ (d+β)*A + (d-β)*B := by
    calc
      _ ≤ (A+B)*(d-|β|) := mul_le_mul_of_nonneg_right size (sub_nonneg.mpr hb)
      _ = (d-|β|)*A + (d-|β|)*B := by ring
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_right (by linarith only [neg_le_abs β]) na)
        (mul_le_mul_of_nonneg_right (sub_le_sub_left (le_abs_self β) d) nb)
  have err : -(d*(d-|β|)) ≤ sin r*cos α*(cos β-cos d) := by
    have e : |sin r*cos α*(cos β-cos d)| ≤ d*(d-|β|) := by
      rw [abs_mul,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans (abs_cos_le_one _))).trans (cosine_error hb)
    exact (abs_le.mp e).1
  have hd : d ≤ 1 := by linarith only [small,abs_nonneg (cos r)]
  have plus := rise hd (show |-β| ≤ d by rwa [abs_neg])
  rw [sin_neg,sub_neg_eq_add,sub_neg_eq_add] at plus
  rw [identity]
  change ((d+β)*A + (d-β)*B)/8 ≤ _
  linarith only [padding,err,mul_le_mul_of_nonneg_right plus na,
    mul_le_mul_of_nonneg_right (rise hd hb) nb]

theorem increment_bounds {r δ y : ℝ} (pr : 0 < r) (small : r*δ ≤ (1-|cos r|)/4)
    (x : ℝ) (hy : |y| ≤ δ) :
    r*δ/4 * spread r x ≤ increment r δ x y ∧
    (r/8)*(δ+y)*(1-cos (r*(1-x))) ≤ increment r δ x y ∧
    (r/8)*(δ-y)*(1-cos (r*(1+x))) ≤ increment r δ x y := by
  have m : |r*y| ≤ r*δ := by
    rw [abs_mul,abs_of_pos pr]
    exact mul_le_mul_of_nonneg_left hy pr.le
  have h := angular_bound r (r*x) m small
  have bound : ((r/8)*(δ+y)*(1-cos (r*(1-x))) + (r/8)*(δ-y)*(1-cos (r*(1+x)))) ≤
      increment r δ x y := by
    unfold increment
    rw [mul_sub r 1 x,mul_add r 1 x,mul_add r x y,mul_add r 1 δ,mul_one]
    convert h using 1
    ring
  have a : 0 ≤ (r/8)*(δ+y) :=
    mul_nonneg (by positivity) (by linarith only [(abs_le.mp hy).1])
  have b : 0 ≤ (r/8)*(δ-y) := mul_nonneg (by positivity) (sub_nonneg.mpr (abs_le.mp hy).2)
  refine ⟨?_,(le_add_of_nonneg_right (mul_nonneg b (sub_nonneg.mpr (cos_le_one _)))).trans bound,
    (le_add_of_nonneg_left (mul_nonneg a (sub_nonneg.mpr (cos_le_one _)))).trans bound⟩
  refine le_trans ?_ bound
  rw [show r*δ/4 = r/8*(δ+y)+r/8*(δ-y) by ring,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) a)
    (mul_le_mul_of_nonneg_left (min_le_right _ _) b)

end Matheron.Profile
