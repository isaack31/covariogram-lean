import KernelProfiles
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Recover the increments of a concave profile from its right derivative.
At zero only the limiting height is used. -/
open MeasureTheory Set Filter Metric
open scoped Topology
noncomputable section
namespace Matheron.Contact

theorem profile_increments {L : ℝ → ℝ} (conc : ConcaveOn ℝ (Ioi 0) L)
    (mono : MonotoneOn L (Ioi 0)) (pos : ∀ x > 0, 0 ≤ L x) :
    ∃ (m : ℝ) (d : ℝ → ℝ), 0 ≤ m ∧ AntitoneOn d (Ioi 0) ∧ (∀ x > 0, 0 ≤ d x) ∧
      ∀ t > 0, IntegrableOn d (Ioc 0 t) ∧ (∫ x in Ioc 0 t, d x) = L t - m := by
  let m := sInf (L '' Ioi 0)
  have nonempty : (L '' Ioi 0).Nonempty := ⟨_,1,(zero_lt_one : (0:ℝ) < 1),rfl⟩
  have lower : (0:ℝ) ∈ lowerBounds (L '' Ioi 0) := by
    rintro _ ⟨x,hx,rfl⟩
    exact pos x hx
  have low (x : ℝ) (px : 0 < x) : m ≤ L x := csInf_le ⟨_,lower⟩ ⟨x,px,rfl⟩
  let G (x : ℝ) := if 0 < x then L x else m
  have agree (x : ℝ) (px : 0 < x) : G x = L x := ite_eq_left px
  have atZero : G 0 = m := ite_eq_right (lt_irrefl _)
  have localEq (x : ℝ) (px : 0 < x) : G =ᶠ[𝓝 x] L :=
    (eventually_gt_nhds px).mono fun y py => agree y py
  have ct : Continuous G := by
    apply continuous_iff_continuousAt.mpr
    intro x
    rcases lt_trichotomy x 0 with neg | rfl | px
    · have eq : G =ᶠ[𝓝 x] fun _ => m :=
        (eventually_lt_nhds neg).mono fun _ h => ite_eq_right (not_lt.mpr h.le)
      exact continuousAt_const.congr eq.symm
    · rw [Metric.continuousAt_iff,atZero]
      intro ε pε
      obtain ⟨_,⟨a,pa,rfl⟩,small⟩ := exists_lt_of_csInf_lt nonempty (lt_add_of_pos_right m pε)
      refine ⟨a,pa,fun y hy => ?_⟩
      rcases le_or_gt y 0 with h | h
      · rw [show G y = m from ite_eq_right (not_lt.mpr h),dist_self]
        exact pε
      · have ya : y ≤ a := (le_abs_self y).trans (by simpa [Real.dist_eq] using hy.le)
        rw [agree y h,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (low y h))]
        linarith only [mono h pa ya,small]
    · exact ((conc.continuousOn isOpen_Ioi).continuousAt (Ioi_mem_nhds px)).congr (localEq x px).symm
  let d (x : ℝ) := -derivWithin (-L) (Ioi x) x
  have der (x : ℝ) (px : 0 < x) : HasDerivWithinAt L (d x) (Ioi x) x := by
    have mem : x ∈ interior (Ioi (0:ℝ)) := by rwa [isOpen_Ioi.interior_eq]
    simpa only [neg_neg,d] using
      (conc.neg.hasDerivWithinAt_rightDeriv_of_mem_interior mem).neg
  have anti : AntitoneOn d (Ioi 0) := by
    have h := conc.neg.monotoneOn_rightDeriv
    rw [isOpen_Ioi.interior_eq] at h
    exact fun _ hx _ hy le => neg_le_neg (h hx hy le)
  have pd (x : ℝ) (px : 0 < x) : 0 ≤ d x := by
    have lt : x < x+1 := by linarith
    have py := px.trans lt
    apply le_trans _ (conc.slope_le_of_hasDerivWithinAt_Ioi px py lt (der x px))
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (mono px py lt.le)) (sub_nonneg.mpr lt.le)
  refine ⟨m,d,le_csInf nonempty lower,anti,pd,fun t pt => ?_⟩
  have rhs (x : ℝ) (hx : x ∈ Ioo 0 t) : HasDerivWithinAt G (d x) (Ioi x) x :=
    (der x hx.1).congr_of_eventuallyEq ((localEq x hx.1).filter_mono nhdsWithin_le_nhds)
      (agree x hx.1)
  have int : IntegrableOn d (Ioc 0 t) :=
    intervalIntegral.integrableOn_deriv_right_of_nonneg ct.continuousOn rhs (fun x hx => pd x hx.1)
  refine ⟨int,?_⟩
  have eq := intervalIntegral.integral_eq_sub_of_hasDeriv_right (f := G) ct.continuousOn
    (by rw [min_eq_left pt.le,max_eq_right pt.le]; exact rhs)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le pt.le).mpr int)
  rwa [intervalIntegral.integral_of_le pt.le,agree t pt,atZero] at eq

end Matheron.Contact
