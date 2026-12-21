import ContactGrid

/-! A finite sampling version of the contact interpolation argument.
Only one shape on each side must be repeated. Neither the other shapes
nor the two slope maps need satisfy any regularity assumption. -/
open Polynomial

namespace Matheron.Contact

variable {ι κ α β : Type*} {x : ι → ℝ} {y : κ → ℝ} {p : ι → ℝ[X]} {q : κ → ℝ[X]}
  {A : ι → α} {B : κ → β} {Z : α → β → ℝ} {d e : ℕ} {r : ι} {b : κ}

/-- Once the column ratio is cleared, agreement at one more row slope
than its degree makes the pivot identity global. -/
theorem finite_cross
    (fac : ∀ i j, Z (A i) (B j) = (p i).eval (y j) * (q j).eval (x i))
    (dp : ∀ i, (p i).natDegree ≤ d) (dq : ∀ j, (q j).natDegree ≤ e)
    (row : Copies x A r ((d+1)*e+1)) (col : Copies y B b (d+1))
    (i : ι) (j : κ) (nz : Z (A i) (B b) ≠ 0) :
    Z (A i) (B j) * Z (A r) (B b) = Z (A i) (B b) * Z (A r) (B j) := by
  classical
  obtain ⟨s,size,inj,hb⟩ := col
  have deg (k : ι) : (p k).degree < s.card := by
    apply degree_le_natDegree.trans_lt
    rw [size]
    exact_mod_cast Nat.lt_succ_of_le (dp k)
  obtain ⟨D,N,clear,ne,bound⟩ :=
    polynomial_ratio x y p q (fun k l => Z (A k) (B l)) fac b j s inj deg
      (fun _ l hl => by rw [hb l hl])
  obtain ⟨t,card,inject,hr⟩ := row
  have small {P : ℝ[X]} (hP : P.natDegree ≤ s.card * e) (u : ℝ) :
      (C u * P).degree < t.card := by
    apply degree_le_natDegree.trans_lt
    rw [size] at hP
    rw [card]
    exact_mod_cast Nat.lt_succ_of_le ((natDegree_C_mul_le u P).trans hP)
  obtain ⟨hD,hN⟩ := bound e dq
  have eq : C (Z (A r) (B b)) * N = C (Z (A r) (B j)) * D := by
    refine eq_of_degrees_lt_of_eval_index_eq t inject (small hN _) (small hD _) ?_
    intro k hk
    rw [eval_mul,eval_C,eval_mul,eval_C,← hr k hk]
    exact (clear k).symm
  have ev := congrArg (eval (x i)) eq
  rw [eval_mul,eval_C,eval_mul,eval_C] at ev
  apply mul_right_cancel₀ (ne i nz)
  linear_combination Z (A r) (B b) * clear i + Z (A i) (B b) * ev

/-- All two-by-two minors vanish, including those involving four shapes
that occur only once. Nonvanishing is needed only in the pivot column. -/
theorem finite_rectangles
    (fac : ∀ i j, Z (A i) (B j) = (p i).eval (y j) * (q j).eval (x i))
    (dp : ∀ i, (p i).natDegree ≤ d) (dq : ∀ j, (q j).natDegree ≤ e)
    (row : Copies x A r ((d+1)*e+1)) (col : Copies y B b (d+1))
    (nz : ∀ i, Z (A i) (B b) ≠ 0) (i k : ι) (j l : κ) :
    Z (A i) (B j) * Z (A k) (B l) = Z (A i) (B l) * Z (A k) (B j) := by
  have h (u : ι) (v : κ) := finite_cross fac dp dq row col u v (nz u)
  apply mul_right_cancel₀ (pow_ne_zero 2 (nz r))
  rw [sq, mul_mul_mul_comm (Z (A i) (B j)) (Z (A k) (B l)),
    mul_mul_mul_comm (Z (A i) (B l)) (Z (A k) (B j)), h i j, h k l, h i l, h k j]
  ring

end Matheron.Contact
