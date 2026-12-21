import PairedMiddle
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! A single integrable majorant for the negative part of the second
difference. The endpoint strips have width π, independent of the body. -/
open Set MeasureTheory Real
noncomputable section
namespace Matheron.Contact.Tangential

def edgeCost (q : ℝ) := π^2 * (63 + 62/(1-q))

def edgeBound (C R q x : ℝ) :=
  (Icc R (R+π)).indicator (fun _ => 63*π*C*R^(q-1)) x +
  62*π^2*C * (Ici R).indicator (fun y => y^(q-2)) x

variable {C R q x W : ℝ}

theorem edge_nonneg (hc : 0 ≤ C) (hR : 0 < R) (q x : ℝ) : 0 ≤ edgeBound C R q x := by
  refine add_nonneg (indicator_nonneg (fun _ _ => by positivity) _)
    (mul_nonneg (by positivity) (indicator_nonneg ?_ _))
  intro y hy
  exact rpow_nonneg (hR.le.trans hy) _

theorem edge_integral (C : ℝ) (hR : 0 < R) (hq : q < 1) :
    Integrable (edgeBound C R q) ∧ (∫ x, edgeBound C R q x) = edgeCost q * C * R^(q-1) := by
  have he : q-2 < -1 := by linarith
  have strip : Integrable ((Icc R (R+π)).indicator (fun _ => 63*π*C*R^(q-1))) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have tail : Integrable ((Ici R).indicator (fun y => y^(q-2))) :=
    (integrable_indicator_iff measurableSet_Ici).mpr
      ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
        (integrableOn_Ioi_rpow_of_lt he hR))
  refine ⟨strip.add (tail.const_mul _),?_⟩
  unfold edgeBound
  rw [integral_add strip (tail.const_mul _),integral_const_mul,
    integral_indicator_const _ measurableSet_Icc,Real.volume_real_Icc_of_le
      (le_add_of_nonneg_right pi_pos.le),add_sub_cancel_left,smul_eq_mul,
    integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,
    integral_Ioi_rpow_of_lt he hR,show q-2+1 = q-1 by ring]
  unfold edgeCost
  rw [show -(R^(q-1))/(q-1) = R^(q-1)/(1-q) by rw [← neg_div_neg_eq (R^(q-1)) (1-q),neg_sub]]
  ring

theorem edge_depth (hc : 0 ≤ C) (hR : 0 < R) (q W x : ℝ) :
    edgeBound C R q (depth W x) ≤ edgeBound C R q x + edgeBound C R q (W-x) := by
  unfold depth
  rcases le_total x (W-x) with h|h
  · rw [min_eq_left h]; exact le_add_of_nonneg_right (edge_nonneg hc hR _ _)
  rw [min_eq_right h]; exact le_add_of_nonneg_left (edge_nonneg hc hR _ _)

theorem edge_first (hc : 0 ≤ C) (hR : 0 < R) (hq : q < 1) (hx : R ≤ x) (hi : x ≤ R+π)
    {f : ℝ} (hf : f ≤ C*x^q) :
    63*(π/x)*f ≤ edgeBound C R q x := by
  have px := hR.trans_le hx
  unfold edgeBound
  rw [indicator_of_mem (show x ∈ Icc R (R+π) from ⟨hx,hi⟩),
    indicator_of_mem (show x ∈ Ici R from hx)]
  calc
    _ ≤ 63*(π/x)*(C*x^q) := mul_le_mul_of_nonneg_left hf (by positivity)
    _ = 63*π*C*x^(q-1) := by rw [rpow_sub_one px.ne']; ring
    _ ≤ 63*π*C*R^(q-1) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hR hx (by linarith)) (by positivity)
    _ ≤ _ := le_add_of_nonneg_right (by positivity)

theorem edge_second (hc : 0 ≤ C) (hR : 0 < R) (hx : R ≤ x)
    {f : ℝ} (hf : f ≤ C*x^q) :
    62*(π/x)^2*f ≤ edgeBound C R q x := by
  have px := hR.trans_le hx
  unfold edgeBound
  rw [indicator_of_mem (show x ∈ Ici R from hx)]
  calc
    _ ≤ 62*(π/x)^2*(C*x^q) := mul_le_mul_of_nonneg_left hf (by positivity)
    _ = 62*π^2*C*x^(q-2) := by rw [rpow_sub px,rpow_two]; ring
    _ ≤ _ := le_add_of_nonneg_left (indicator_nonneg (fun _ _ => by positivity) _)

end Matheron.Contact.Tangential
