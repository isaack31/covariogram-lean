import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Analysis.Convex.Topology

open MeasureTheory Set Metric
open scoped Pointwise
noncomputable section
namespace Matheron.Fibre

def unitSegment : Set ℝ := Icc (-1) 1

def moment (t : ℂ) (A : Set ℝ) := ∫ z in A, Complex.exp (t*z)

theorem interval_moment {t : ℂ} (ht : t ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    moment t (Icc a b) = (Complex.exp (t*b) - Complex.exp (t*a)) / t := by
  rw [moment,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,
    integral_exp_mul_complex ht]

private theorem as_interval {A : Set ℝ} (ca : IsCompact A) (va : Convex ℝ A)
    (ne : A.Nonempty) : ∃ a b, a ≤ b ∧ A = Icc a b := by
  exact ⟨_,_,csInf_le_csSup ne ca.bddBelow ca.bddAbove,
    eq_Icc_csInf_csSup_of_connected_bdd_closed ⟨ne,va.isPreconnected⟩ ca.bddBelow
      ca.bddAbove ca.isClosed⟩

/-- The extra integral over the unit extrusion records both endpoints.
This formula includes zero-length and empty fibres. -/
theorem extrusion {A B : Set ℝ} (ca : IsCompact A) (va : Convex ℝ A)
    (cb : IsCompact B) (vb : Convex ℝ B) (t : ℂ) :
    (Complex.exp t - Complex.exp (-t)) * moment t (A+B) =
      t * (moment t (A+unitSegment) * moment t B + moment t A * moment t (B+unitSegment) -
        (Complex.exp t + Complex.exp (-t)) * moment t A * moment t B) := by
  by_cases ht : t = 0
  · simp [ht]
  rcases A.eq_empty_or_nonempty with h|ha
  · simp [h,moment]
  rcases B.eq_empty_or_nonempty with h|hb
  · simp [h,moment]
  obtain ⟨a,b,ab,rfl⟩ := as_interval ca va ha
  obtain ⟨c,d,cd,rfl⟩ := as_interval cb vb hb
  have one : (-1:ℝ) ≤ 1 := by norm_num
  rw [unitSegment,Icc_add_Icc ab cd,Icc_add_Icc ab one,Icc_add_Icc cd one,
    interval_moment ht (add_le_add ab cd),interval_moment ht (add_le_add ab one),
    interval_moment ht cd,interval_moment ht ab,interval_moment ht (add_le_add cd one)]
  simp only [Complex.ofReal_add,Complex.ofReal_neg,Complex.ofReal_one,mul_add,mul_neg,
    mul_one,Complex.exp_add]
  field_simp
  ring

/-- Algebraic factorization for the centred extrusion, using values at
a dual variable and at its negative. -/
theorem defect (a a' r r' b b' s s' c : ℂ) :
    (r*b+a*s-c*a*b) * (r'*b'+a'*s'-c*a'*b') -
      (r*b'+a*s'-c*a*b') * (r'*b+a'*s-c*a'*b) =
        -(r*a'-a*r') * (s*b'-b*s') := by
  ring

end Matheron.Fibre
