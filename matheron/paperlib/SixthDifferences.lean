import PhaseIncrement
import Mathlib.Analysis.Convex.Function

/-! Discrete curvature of a section density F⁶ in dimension six.
Only a lower bound for the signed second difference is needed. -/
open Set MeasureTheory Real
noncomputable section
namespace Matheron.Contact.Tangential

private theorem sixth_first {x y e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (lo : 0 ≤ e) (hi : e ≤ 1) (le : y ≤ (1+e)*x) :
    -(63*e*x^6) ≤ x^6 - y^6 := by
  have H := pow_le_pow_left₀ hy le 6
  rw [mul_pow] at H
  have bd : (1+e)^6 ≤ 1+63*e := by
    have q (n : ℕ) (hn : 1 ≤ n) : e^n ≤ e := pow_le_of_le_one lo hi (Nat.ne_of_gt hn)
    linarith only [q 2 (by decide),q 3 (by decide),q 4 (by decide),q 5 (by decide),q 6 (by decide)]
  linarith only [H,mul_le_mul_of_nonneg_right bd (pow_nonneg hx 6)]

private theorem sixth_second {x y z e : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (lo : 0 ≤ e) (hi : e ≤ 1) (a : (1-e)*x ≤ y) (b : (1-e)*x ≤ z)
    (mid : y+z ≤ 2*x) :
    -(62*e^2*x^6) ≤ 2*x^6 - y^6 - z^6 := by
  let v := y-x
  have ab : |v| ≤ e*x := abs_le.mpr ⟨by unfold v; linarith,by unfold v; linarith⟩
  have bd (n : ℕ) (hn : 2 ≤ n) (ev : Even n) : v^n ≤ e^2*x^n := by
    rw [← ev.pow_abs]
    have h := pow_le_pow_left₀ (abs_nonneg _) ab n
    rw [mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one lo hi hn) (pow_nonneg hx _))
  have h := pow_le_pow_left₀ hz (show z ≤ x-v by unfold v; linarith) 6
  rw [show y = x+v by unfold v; ring]
  linarith only [h,mul_le_mul_of_nonneg_left (bd 2 (by decide) (by decide)) (sq_nonneg (x^2)),
    mul_le_mul_of_nonneg_left (bd 4 (by decide) (by decide)) (sq_nonneg x),
    bd 6 (by decide) (by decide)]

def depth (W x : ℝ) := min x (W-x)

structure SixthRoot (F : ℝ → ℝ) (W : ℝ) : Prop where
  concave : ConcaveOn ℝ (Icc 0 W) F
  nonneg : ∀ x ∈ Icc 0 W, 0 ≤ F x

namespace SixthRoot
variable {F : ℝ → ℝ} {W x : ℝ}

theorem variation (h : SixthRoot F W) (far : π ≤ depth W x) :
    |F (x+π)^6-F x^6| ≤ 63*(π/depth W x)*F x^6 ∧
    |F (x-π)^6-F x^6| ≤ 63*(π/depth W x)*F x^6 ∧
    -(62*(π/depth W x)^2*F x^6) ≤ 2*F x^6 - F (x+π)^6 - F (x-π)^6 := by
  let d := depth W x
  have pd : 0 < d := pi_pos.trans_le far
  have l : d ≤ x := min_le_left _ _
  have r : d ≤ W-x := min_le_right _ _
  have hx : x ∈ Icc 0 W := ⟨by linarith,by linarith⟩
  have hy : x+π ∈ Icc 0 W := ⟨by linarith [pi_pos],by linarith⟩
  have hz : x-π ∈ Icc 0 W := ⟨by linarith,by linarith [pi_pos]⟩
  let e := π/d
  have lo : 0 ≤ e := (div_pos pi_pos pd).le
  have hi : e ≤ 1 := (div_le_one pd).mpr far
  have ed : e*d = π := div_mul_cancel₀ _ pd.ne'
  have bound (y : ℝ) (hy : y ∈ Icc 0 W) :
      (1-e)*F x ≤ F ((1-e)*x + e*y) :=
    (le_add_of_nonneg_right (mul_nonneg lo (h.nonneg y hy))).trans
      (h.concave.2 hx hy (sub_nonneg.mpr hi) lo (sub_add_cancel _ _))
  have a := bound (x+d) ⟨by linarith,by linarith⟩
  have b := bound (x-d) ⟨by linarith,by linarith⟩
  rw [show (1-e)*x+e*(x+d) = x+π by linarith only [ed]] at a
  rw [show (1-e)*x+e*(x-d) = x-π by linarith only [ed]] at b
  have mid := h.concave.2 hy hz (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul,show (1:ℝ)/2*(x+π)+1/2*(x-π) = x by ring] at mid
  have step (y : ℝ) (hy : y ∈ Icc 0 W) (low : (1-e)*F x ≤ F y)
      (up : F y ≤ (1+e)*F x) : |F y^6-F x^6| ≤ 63*e*F x^6 := by
    refine abs_le.mpr ⟨?_,by linarith only [sixth_first (h.nonneg _ hx) (h.nonneg _ hy) lo hi up]⟩
    have H := one_add_mul_le_pow (show -2 ≤ -e by linarith) 6
    norm_num at H
    have bern : 1-63*e ≤ (1-e)^6 := by linarith only [H,lo]
    have bot := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hi) (h.nonneg _ hx)) low 6
    rw [mul_pow] at bot
    linarith only [bot,mul_le_mul_of_nonneg_right bern (pow_nonneg (h.nonneg _ hx) 6)]
  exact ⟨step _ hy a (by linarith only [mid,b]),step _ hz b (by linarith only [mid,a]),
    sixth_second (h.nonneg _ hx) (h.nonneg _ hz) lo hi a b (by linarith)⟩

theorem neighbours (h : SixthRoot F W) (far : π ≤ depth W x) :
    -(63*(π/depth W x)*F x^6) ≤ F x^6 - F (x+π)^6 ∧
    -(63*(π/depth W x)*F x^6) ≤ F x^6 - F (x-π)^6 ∧
    -(62*(π/depth W x)^2*F x^6) ≤ 2*F x^6 - F (x+π)^6 - F (x-π)^6 := by
  obtain ⟨p,m,b⟩ := h.variation far
  exact ⟨by linarith only [(abs_le.mp p).2],by linarith only [(abs_le.mp m).2],b⟩

end SixthRoot
end Matheron.Contact.Tangential
