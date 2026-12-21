import InfiniteNewton
import Mathlib.Algebra.Polynomial.BigOperators

/-! Newton's identities transport polynomiality from powers of
individual reciprocal zeros to powers of their k-fold products. -/
open Set Polynomial Matheron.Contact
open scoped Topology
noncomputable section
namespace Matheron.Liu

theorem newton_slopes {b : ℂ → ℕ → ℂ}
    (sq : ∀ z, Summable (fun i => ‖b z i‖ ^ 2))
    (moment : ∀ d : ℕ, 2 ≤ d → ∃ q : ℂ[X], q.natDegree ≤ d ∧
      ∀ z, q.eval z = ∑' i, b z i ^ d) (d : ℕ) (hd : 2 ≤ d) (k : ℕ) :
    ∃ Q : ℂ[X], Q.natDegree ≤ k*d ∧ ∀ z, Q.eval z = elementary (b z) d k := by
  classical
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases zero : k = 0
    · subst k
      refine ⟨1,by simp,fun z => ?_⟩
      have lim := elementary_limit 0 (sq z) hd
      simp only [Finset.powersetCard_zero,Finset.sum_singleton,Finset.prod_empty,one_pow] at lim
      rw [eval_one]
      exact tendsto_nhds_unique tendsto_const_nhds lim
    let J := (Finset.antidiagonal k).filter (fun a => a.1 < k)
    have each (a : ℕ × ℕ) (ha : a ∈ J) : ∃ q : ℂ[X], q.natDegree ≤ k*d ∧
        ∀ z, q.eval z = (-1:ℂ)^a.1 * elementary (b z) d a.1 *
          (∑' i, b z i ^ (d*a.2)) := by
      obtain ⟨mem,lt⟩ := Finset.mem_filter.mp ha
      have eq := Finset.mem_antidiagonal.mp mem
      obtain ⟨p,hp,ep⟩ := ih a.1 lt
      obtain ⟨q,hq,eq'⟩ := moment (d*a.2) (hd.trans (Nat.le_mul_of_pos_right _ (by omega)))
      refine ⟨C ((-1:ℂ)^a.1) * p * q,natDegree_mul_le.trans ?_,?_⟩
      · have lb : (C ((-1:ℂ)^a.1) * p).natDegree ≤ a.1*d :=
          natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact hp)
        exact (Nat.add_le_add lb hq).trans_eq (by rw [mul_comm d,← add_mul,eq])
      · intro z
        rw [eval_mul,eval_mul,eval_C,ep,eq']
    choose! q deg ev using each
    let c := (k:ℂ)⁻¹ * (-1:ℂ)^(k+1)
    refine ⟨C c * ∑ a ∈ J, q a,natDegree_mul_le.trans ?_,?_⟩
    · rw [natDegree_C,zero_add]
      exact natDegree_sum_le_of_forall_le J q deg
    · intro z
      rw [eval_mul,eval_C,eval_finsetSum]
      unfold c
      rw [mul_assoc,Finset.sum_congr rfl (fun a ha => ev a ha z)]
      have eq := infinite_newton k (sq z) hd
      exact (congrArg (fun x => (k:ℂ)⁻¹ * x) eq.symm).trans
        (inv_mul_cancel_left₀ (by exact_mod_cast zero) _)

end Matheron.Liu
