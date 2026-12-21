import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! On a single period, the sliding half-period increment of a concave
length is decreasing. Its cosine integral detects strict bending. -/
open Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact.Jumps

open Set Real

namespace Period
variable {D : ℝ → ℝ}

def diff (D : ℝ → ℝ) (t : ℝ) := D (t+π) - D t

theorem anti (h : ConcaveOn ℝ (Icc 0 (2*π)) D) : AntitoneOn (diff D) (Icc 0 π) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl|e
  · exact le_rfl
  have X : x ∈ Icc 0 (2*π) := ⟨hx.1,by linarith [hx.2,pi_pos]⟩
  have Y : y+π ∈ Icc 0 (2*π) := ⟨by linarith [hy.1,pi_pos],by linarith [hy.2]⟩
  have H := (h.neg.secant_mono_aux2 X Y (lt_add_of_pos_right x pi_pos)
    (by linarith : x+π < y+π)).trans (h.neg.secant_mono_aux3 X Y e (lt_add_of_pos_right y pi_pos))
  rw [add_sub_cancel_left,add_sub_cancel_left,div_le_div_iff_of_pos_right pi_pos] at H
  simp only [Pi.neg_apply] at H
  unfold diff
  linarith only [H]

theorem straight (h : ConcaveOn ℝ (Icc 0 (2*π)) D) (e : diff D 0 = diff D π)
    (x : ℝ) (hx : x ∈ Icc 0 (2*π)) :
    D x = D 0 + x * ((D (2*π) - D 0) / (2*π)) := by
  let k := (D (2*π) - D 0) / (2*π)
  have p : 0 < 2*π := by positivity
  have edge : k * (2*π) = D (2*π) - D 0 := div_mul_cancel₀ _ p.ne'
  have low (t : ℝ) (ht : t ∈ Icc 0 (2*π)) : D 0 + t*k ≤ D t := by
    have H := h.2 (left_mem_Icc.mpr p.le) (right_mem_Icc.mpr p.le)
      (sub_nonneg.mpr ((div_le_one p).mpr ht.2)) (div_nonneg ht.1 p.le) (sub_add_cancel _ _)
    simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ p.ne'] at H
    exact le_trans (le_of_eq (by unfold k; ring)) H
  have ht : 2*π-x ∈ Icc 0 (2*π) := ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  have mid := h.2 hx ht (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)
  simp only [smul_eq_mul, show 1/2*x + 1/2*(2*π-x) = π by ring] at mid
  simp only [diff, zero_add, ← two_mul] at e
  change D x = D 0 + x * k
  linarith only [mid,low x hx,low _ ht,edge,e]

def test (D : ℝ → ℝ) := ∫ t in (0:ℝ)..π, cos t * diff D t

theorem rigid (hc : Continuous D) (h : ConcaveOn ℝ (Icc 0 (2*π)) D) :
    0 ≤ test D ∧ (test D = 0 → diff D 0 = diff D π) := by
  let f (t : ℝ) := cos t * (diff D t - diff D (π/2))
  have cf : Continuous (diff D) := by unfold diff; fun_prop
  have co : Continuous f := by unfold f; fun_prop
  have hn : ∀ t ∈ Icc 0 π, 0 ≤ f t := by
    intro t ht
    have m : π/2 ∈ Icc 0 π := ⟨by positivity,by linarith [pi_pos]⟩
    rcases le_total t (π/2) with l|l
    · exact mul_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [ht.1,pi_pos],l⟩)
        (sub_nonneg.mpr (anti h ht m l))
    exact mul_nonneg_of_nonpos_of_nonpos
      (cos_nonpos_of_pi_div_two_le_of_le l (by linarith [ht.2,pi_pos]))
      (sub_nonpos.mpr (anti h m ht l))
  have e : test D = ∫ t in (0:ℝ)..π, f t := by
    simp only [f, mul_sub]
    have h₁ : Continuous (fun t => cos t * diff D t) := continuous_cos.mul cf
    have h₂ : Continuous (fun t => cos t * diff D (π/2)) := continuous_cos.mul continuous_const
    rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, integral_cos, sin_pi, sin_zero]
    simp [test]
  rw [e]
  refine ⟨intervalIntegral.integral_nonneg pi_pos.le hn, fun hz => ?_⟩
  have zero {t : ℝ} (ht : t ∈ Icc 0 π) : f t = 0 := by
    refine le_antisymm (not_lt.mp fun ht' => ?_) (hn t ht)
    exact (intervalIntegral.integral_pos pi_pos co.continuousOn (fun u hu => hn u (Ioc_subset_Icc_self hu)) ⟨t,ht,ht'⟩).ne' hz
  have z := zero (left_mem_Icc.mpr pi_pos.le)
  have p := zero (right_mem_Icc.mpr pi_pos.le)
  simp only [f,cos_zero,cos_pi,one_mul,neg_mul] at z p
  linarith

end Period

end Matheron.Contact.Jumps
