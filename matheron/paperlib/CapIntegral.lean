import DiagonalTriangle
import AffineCos

/-! A one-dimensional bound for the excess in a diagonal section.
Integrating the two linear sides accounts for the whole cap. -/
open Real MeasureTheory Set
noncomputable section
namespace Matheron.FourRays

variable {l m r A B : ℝ}

private theorem trapezoid (a b k c : ℝ) (ab : a ≤ b) :
    (∫ x in Ioc a b, k*x+c) = (b-a)*((k*a+c)+(k*b+c))/2 := by
  have der (s : ℝ) (_ : s ∈ uIcc a b) :
      HasDerivAt (fun x : ℝ => k*x^2/2+c*x) (k*s+c) s := by
    convert ((((hasDerivAt_id' s).pow 2).const_mul k).div_const 2).add
      (hasDerivAt_const_mul (x := s) c) using 1
    ring
  have cont : Continuous (fun x => k*x+c) := by fun_prop
  rw [← intervalIntegral.integral_of_le ab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt der (cont.intervalIntegrable _ _)]
  ring

theorem Cap.budget (h : Cap l m r A B) :
    ∃ G : ℝ → ℝ, Integrable G ∧ (∀ s, 0 ≤ G s) ∧ (∫ s, G s) ≤ 0.045 ∧
      ∀ s u : ℝ, 0 < u → u ≤ A*(s-l) → u ≤ B*(r-s) → u ≤ G s := by
  let L := (Ioc l m).indicator (fun x => A*x+(-A*l))
  let R := (Ioc m r).indicator (fun x => -B*x+B*r)
  have cut {a b k c : ℝ} : Integrable ((Ioc a b).indicator (fun x => k*x+c)) := by
    have cont : Continuous (fun x => k*x+c) := by fun_prop
    exact (integrable_indicator_iff measurableSet_Ioc).mpr (cont.intervalIntegrable a b).1
  have il : Integrable L := cut
  have ir : Integrable R := cut
  refine ⟨fun s => L s+R s,il.add ir,?_,?_,?_⟩
  · intro s
    apply add_nonneg
    · by_cases hs : s ∈ Ioc l m
      · rw [show L s = A*s+(-A*l) from indicator_of_mem hs _]
        linarith only [mul_nonneg h.rise (sub_nonneg.mpr hs.1.le)]
      · exact le_of_eq (indicator_of_notMem hs _).symm
    · by_cases hs : s ∈ Ioc m r
      · rw [show R s = -B*s+B*r from indicator_of_mem hs _]
        linarith only [mul_nonneg h.fall (sub_nonneg.mpr hs.2)]
      · exact le_of_eq (indicator_of_notMem hs _).symm
  · rw [integral_add il ir]
    unfold L R
    rw [integral_indicator measurableSet_Ioc,integral_indicator measurableSet_Ioc,
      trapezoid _ _ _ _ h.left,trapezoid _ _ _ _ h.right]
    have big := mul_le_mul h.span h.height
      (mul_nonneg h.rise (sub_nonneg.mpr h.left)) (by norm_num)
    linarith only [big,congrArg (fun x : ℝ => (r-m)*x) h.peak]
  · intro s u pos up down
    have sl : l < s := sub_pos.mp (pos_of_mul_pos_right (pos.trans_le up) h.rise)
    have sr : s < r := sub_pos.mp (pos_of_mul_pos_right (pos.trans_le down) h.fall)
    change u ≤ L s + R s
    unfold L R
    rcases le_or_gt s m with hs|lt
    · rw [indicator_of_mem (show s ∈ Ioc l m from ⟨sl,hs⟩),
        indicator_of_notMem (show s ∉ Ioc m r from fun e => hs.not_gt e.1)]
      linarith only [up]
    · rw [indicator_of_notMem (show s ∉ Ioc l m from fun e => lt.not_ge e.2),
          indicator_of_mem (show s ∈ Ioc m r from ⟨lt,sr.le⟩)]
      linarith only [down]

end Matheron.FourRays
