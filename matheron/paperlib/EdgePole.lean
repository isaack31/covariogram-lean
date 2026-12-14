import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.RingTheory.EuclideanDomain

open Filter Polynomial
open scoped Topology NNReal
namespace Matheron.Edge

/-- A nonconstant ratio with equal degrees has a genuine pole. At this
point every continuous identity QF = PG forces G to vanish, even when
the unreduced numerator and denominator share this particular root. -/
theorem pole_forces_zero {P Q : ℂ[X]} (hp : P ≠ 0) (hq : Q ≠ 0)
    (deg : P.natDegree = Q.natDegree)
    (varies : ∃ x y : ℂ, P.eval x * Q.eval y ≠ P.eval y * Q.eval x) :
    ∃ z, Q.IsRoot z ∧ ∀ F G : ℂ → ℂ, Continuous F → Continuous G →
      (∀ t, Q.eval t * F t = P.eval t * G t) → G z = 0 := by
  let D := GCDMonoid.gcd P Q
  let p := P / D
  let q := Q / D
  have hd : D ≠ 0 := gcd_ne_zero_of_right hq
  have pe : D*p = P := EuclideanDomain.mul_div_cancel' hd (GCDMonoid.gcd_dvd_left P Q)
  have qe : D*q = Q := EuclideanDomain.mul_div_cancel' hd (GCDMonoid.gcd_dvd_right P Q)
  have pn : p ≠ 0 := left_div_gcd_ne_zero hp
  have qn : q ≠ 0 := right_div_gcd_ne_zero hq
  have d : 0 < q.degree := by
    by_contra! h
    have q0 := eq_C_of_degree_le_zero h
    rw [← pe, ← qe, natDegree_mul hd pn, natDegree_mul hd qn] at deg
    have qd : q.natDegree = 0 := by rw [q0, natDegree_C]
    have p0 := eq_C_of_natDegree_eq_zero ((Nat.add_left_cancel deg).trans qd)
    obtain ⟨x,y,hxy⟩ := varies
    apply hxy
    rw [← pe, ← qe, p0, q0]
    simp only [eval_mul, eval_C]
    ring
  obtain ⟨z,hz⟩ := Complex.exists_root d
  change q.eval z = 0 at hz
  have cop : IsCoprime p q := isCoprime_div_gcd_div_gcd hq
  have nz : p.eval z ≠ 0 := by
    obtain ⟨a,b,e⟩ := cop
    intro he
    have h := congrArg (eval z) e
    simp [he, hz] at h
  refine ⟨z, by rw [IsRoot.def, ← qe, eval_mul, hz, mul_zero], ?_⟩
  intro F G cf cg eq
  have dense : Dense {t : ℂ | D.eval t ≠ 0} :=
    (finite_setOfPred_isRoot hd).countable.dense_compl (𝕜 := ℂ)
  have cross : (fun t => q.eval t * F t) = (fun t => p.eval t * G t) := by
    apply Continuous.ext_on dense (q.continuous.mul cf) (p.continuous.mul cg)
    intro t ht
    change q.eval t * F t = p.eval t * G t
    apply mul_left_cancel₀ (show D.eval t ≠ 0 from ht)
    simpa only [← pe, ← qe, eval_mul, mul_assoc] using eq t
  have h := congrFun cross z
  simpa only [hz, zero_mul, eq_comm (a := (0 : ℂ)), mul_eq_zero,
    or_iff_right nz] using h

end Matheron.Edge
