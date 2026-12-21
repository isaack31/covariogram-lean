import TranslateRank

/-! Two rational observations of the same real parameter satisfy a
nontrivial polynomial relation. Homogenizing the second variable only
to its actual degree will let us specialize at a pole. -/
open Polynomial Set Module
noncomputable section
namespace Matheron.DoubleTilt

variable {κ : Type} {y X Y : κ → ℝ}

def RationalSamples (y X : κ → ℝ) :=
  ∃ A B : Polynomial ℝ, ∀ j, X j = (A.eval (y j))/(B.eval (y j)) ∧ B.eval (y j) ≠ 0

private theorem bidegree (A B C D : Polynomial ℝ) :
    ∃ (n : ℕ) (c : Fin (n+1) × Fin (n+1) → ℝ), (∃ k, c k ≠ 0) ∧
      ∑ k, Polynomial.C (c k) *
        (A^k.1.val * B^(n-k.1.val) * (C^k.2.val * D^(n-k.2.val))) = 0 := by
  let n := A.natDegree + B.natDegree + C.natDegree + D.natDegree + 1
  let p (k : Fin (n+1) × Fin (n+1)) :=
    A^k.1.val * B^(n-k.1.val) * (C^k.2.val * D^(n-k.2.val))
  have bound (k) : (p k).natDegree ≤ n*n := by
    have pair (a b : Polynomial ℝ) (i : Fin (n+1)) :
        (a^i.val * b^(n-i.val)).natDegree ≤ n*a.natDegree + n*b.natDegree := by
      apply natDegree_mul_le.trans
      rw [natDegree_pow,natDegree_pow]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.isLt))
        (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    apply natDegree_mul_le.trans
    apply (Nat.add_le_add (pair A B k.1) (pair C D k.2)).trans
    rw [← Nat.mul_add,← Nat.mul_add,← Nat.mul_add]
    exact Nat.mul_le_mul_left n (by unfold n;omega)
  let v (k) (i : Fin (n*n+1)) := (p k).coeff i
  have dep : ¬ LinearIndependent ℝ v := by
    intro h
    have le := h.fintype_card_le_finrank
    simp only [Fintype.card_prod,Fintype.card_fin,finrank_pi] at le
    have pos : 0 < n := Nat.succ_pos _
    nlinarith
  obtain ⟨c,hc,nz⟩ := Fintype.not_linearIndependent_iff.mp dep
  refine ⟨n,c,nz,?_⟩
  ext i
  change (∑ k, Polynomial.C (c k) * p k).coeff i = _
  simp only [finsetSum_coeff,coeff_C_mul,coeff_zero]
  by_cases hi : i < n*n+1
  · simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,v]
      using congrFun hc ⟨i,hi⟩
  exact Finset.sum_eq_zero fun k _ => by
    rw [coeff_eq_zero_of_natDegree_lt ((bound k).trans_lt (by omega)),mul_zero]

theorem clear_power {K : Type*} [Field K] {x y : K} (hy : y ≠ 0) {i n : ℕ} (le : i ≤ n) :
    x^i * y^(n-i) = (x/y)^i * y^n := by
  have e : y^n = y^i * y^(n-i) := by rw [← pow_add,Nat.add_sub_of_le le]
  rw [div_pow,e,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hy)]

theorem RationalSamples.relation (x : RationalSamples y X) (z : RationalSamples y Y) :
    ∃ (n : ℕ) (c : Fin (n+1) × Fin (n+1) → ℝ) (m : Fin (n+1)),
      (∃ i, c (i,m) ≠ 0) ∧ (∀ k, c k ≠ 0 → k.2 ≤ m) ∧
      ∀ j, ∑ k, c k * (X j)^k.1.val * (Y j)^k.2.val = 0 := by
  classical
  obtain ⟨A,B,x⟩ := x
  obtain ⟨C,D,z⟩ := z
  obtain ⟨n,c,⟨k,hk⟩,eq⟩ := bidegree A B C D
  let S := Finset.univ.filter fun k => c k ≠ 0
  obtain ⟨l,hl,max⟩ := S.exists_max_image Prod.snd
    ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  refine ⟨n,c,l.2,⟨l.1,(Finset.mem_filter.mp hl).2⟩,
    fun k h => max k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),fun j => ?_⟩
  have e := congrArg (eval (y j)) eq
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_zero] at e
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero n (x j).2) (pow_ne_zero n (z j).2))
  rw [zero_mul,← e,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(x j).1,(z j).1,clear_power (x j).2 (Nat.le_of_lt_succ k.1.isLt),
    clear_power (z j).2 (Nat.le_of_lt_succ k.2.isLt)]
  ring

end Matheron.DoubleTilt
