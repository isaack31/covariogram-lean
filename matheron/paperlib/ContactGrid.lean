import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open Polynomial

namespace Matheron.Contact

variable {ι κ : Type*} [DecidableEq κ]
/-- Clear the denominators of the interpolated ratio of two columns.
Both polynomials have degree at most the number of samples times the
column degree bound. Only the reference entry at a test row must be nonzero. -/
theorem polynomial_ratio (x : ι → ℝ) (y : κ → ℝ) (p : ι → ℝ[X]) (q : κ → ℝ[X])
    (Z : ι → κ → ℝ) (fac : ∀ i j, Z i j = (p i).eval (y j) * (q j).eval (x i))
    (base col : κ)
    (s : Finset κ) (inj : Set.InjOn y s) (deg : ∀ i, (p i).degree < s.card)
    (repeatCol : ∀ i, ∀ j ∈ s, Z i j = Z i base) :
    ∃ D N : ℝ[X], (∀ k, Z k col * D.eval (x k) = Z k base * N.eval (x k)) ∧
      (∀ i, Z i base ≠ 0 → D.eval (x i) ≠ 0) ∧
      ∀ e : ℕ, (∀ j, (q j).natDegree ≤ e) →
        D.natDegree ≤ s.card * e ∧ N.natDegree ≤ s.card * e := by
  let D : ℝ[X] := ∏ j ∈ s, q j
  let N : ℝ[X] := q col * ∑ j ∈ s,
    C ((Lagrange.basis s y j).eval (y col)) * ∏ k ∈ s.erase j, q k
  have clear (k : ι) : Z k col * D.eval (x k) = Z k base * N.eval (x k) := by
    have interp := congrArg (eval (y col)) (Lagrange.eq_interpolate inj (deg k))
    rw [Lagrange.interpolate_apply, eval_finsetSum] at interp
    simp only [eval_mul, eval_C] at interp
    dsimp only [D, N]
    rw [fac k col, interp, eval_prod, eval_mul, eval_finsetSum, mul_assoc,
      Finset.sum_mul, ← mul_assoc (Z k base), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [eval_mul, eval_C, eval_prod, ← Finset.mul_prod_erase s
      (fun j => (q j).eval (x k)) hj, ← repeatCol k j hj, fac k j]
    ring
  refine ⟨D,N,clear,?_,?_⟩
  · intro i nz
    dsimp only [D]
    rw [eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j hj h => nz ?_
    rw [← repeatCol i j hj, fac, h, mul_zero]
  intro e bound
  have prod (t : Finset κ) : (∏ j ∈ t, q j).natDegree ≤ t.card * e := by
    refine (natDegree_prod_le t q).trans ?_
    simpa only [Finset.sum_const, smul_eq_mul] using
      Finset.sum_le_sum (s := t) (fun j _ => bound j)
  refine ⟨prod s, ?_⟩
  dsimp only [N]
  rw [Finset.mul_sum]
  apply natDegree_sum_le_of_forall_le
  intro j hj
  refine natDegree_mul_le.trans ((Nat.add_le_add (bound col)
    ((natDegree_C_mul_le _ _).trans (prod (s.erase j)))).trans ?_)
  rw [Finset.card_erase_of_mem hj, add_comm, ← Nat.succ_mul]
  have pos := Finset.card_pos.mpr (show s.Nonempty from ⟨j,hj⟩)
  exact Nat.mul_le_mul_right e (by omega)

/-- Only one value in the reference column is used for division. -/
private theorem separate_at (x : ι → ℝ) (y : κ → ℝ) (p : ι → ℝ[X]) (q : κ → ℝ[X])
    (Z : ι → κ → ℝ) (fac : ∀ i j, Z i j = (p i).eval (y j) * (q j).eval (x i))
    (base col : κ) (row : ι)
    (s : Finset κ) (inj : Set.InjOn y s) (deg : ∀ i, (p i).degree < s.card)
    (repeatCol : ∀ i, ∀ j ∈ s, Z i j = Z i base)
    (repeatRow : (x '' {i | Z i base = Z row base ∧ Z i col = Z row col}).Infinite)
    (i : ι) (nz : Z i base ≠ 0) :
    Z i col * Z row base = Z i base * Z row col := by
  obtain ⟨D,N,clear,ne,_⟩ := polynomial_ratio x y p q Z fac base col s inj deg repeatCol
  have globalEq : C (Z row base) * N = C (Z row col) * D := by
    apply eq_of_infinite_eval_eq
    refine repeatRow.mono ?_
    rintro _ ⟨k, ⟨hb, hc⟩, rfl⟩
    change eval (x k) _ = eval (x k) _
    rw [eval_mul (q := D), eval_C, eval_mul (q := N), eval_C, ← hb, ← hc]
    exact (clear k).symm
  have ev := congrArg (eval (x i)) globalEq
  rw [eval_mul (q := D), eval_C, eval_mul (q := N), eval_C] at ev
  apply mul_right_cancel₀ (ne i nz)
  linear_combination Z row base * clear i + Z i base * ev

/-- At fixed real frequency the transform of a sum of two shapes is a
product of two polynomials, each in the opposite slope. Interpolation on
one repeated column and constancy on infinitely many row slopes force
the unnormalised two-by-two determinant to vanish. -/
theorem separate (x : ι → ℝ) (y : κ → ℝ) (p : ι → ℝ[X]) (q : κ → ℝ[X])
    (Z : ι → κ → ℝ) (fac : ∀ i j, Z i j = (p i).eval (y j) * (q j).eval (x i))
    (base col : κ) (row : ι) (nz : ∀ i, Z i base ≠ 0)
    (s : Finset κ) (inj : Set.InjOn y s) (deg : ∀ i, (p i).degree < s.card)
    (repeatCol : ∀ i, ∀ j ∈ s, Z i j = Z i base)
    (repeatRow : (x '' {i | Z i base = Z row base ∧ Z i col = Z row col}).Infinite)
    (i : ι) :
    Z i col * Z row base = Z i base * Z row col := by
  exact separate_at x y p q Z fac base col row s inj deg repeatCol repeatRow i (nz i)

/-- Repetition means repetition at distinct slopes. Opposite
orientations can have the same slope and different indices. -/
def Recurs {α β : Type*} (x : α → ℝ) (A : α → β) (i : α) : Prop :=
  (x '' {r | A r = A i}).Infinite

theorem exists_recurs {α β : Type*} {x : α → ℝ} {A : α → β}
    (many : ¬ (Set.range x).Countable) (few : (Set.range A).Countable) :
    ∃ i, Recurs x A i := by
  by_contra! h
  have small : ∀ t ∈ Set.range A, (x '' {r | A r = t}).Countable := by
    rintro _ ⟨i,rfl⟩
    exact (Set.not_infinite.mp (h i)).countable
  apply many
  apply (few.biUnion small).mono
  rintro _ ⟨i,rfl⟩
  exact Set.mem_iUnion₂.mpr ⟨A i,⟨i,rfl⟩,i,rfl,rfl⟩

/-- Equal shapes at a specified number of different slopes. -/
def Copies {α β : Type*} (x : α → ℝ) (A : α → β) (i : α) (m : ℕ) : Prop :=
  ∃ s : Finset α, s.card = m ∧ Set.InjOn x s ∧ ∀ k ∈ s, A k = A i

theorem Recurs.copies {α β : Type*} {x : α → ℝ} {A : α → β} {i : α}
    (h : Recurs x A i) (m : ℕ) : Copies x A i m := by
  classical
  obtain ⟨t,sub,card⟩ := Set.Infinite.exists_subset_card_eq h m
  obtain ⟨s,hs,inj,eq⟩ :=
    Finset.exists_subset_injOn_image_eq_of_surjOn {k | A k = A i} t (f := x) sub
  exact ⟨s, (Finset.card_image_iff.mpr inj).symm.trans ((congrArg Finset.card eq).trans card),
    inj, fun _ hk => hs hk⟩

section Grids

omit [DecidableEq κ]

variable {α β : Type*} {x : ι → ℝ} {y : κ → ℝ} {p : ι → ℝ[X]} {q : κ → ℝ[X]}
  {A : ι → α} {B : κ → β} {Z : α → β → ℝ} {d : ℕ}

theorem cross_at
    (fac : ∀ i j, Z (A i) (B j) = (p i).eval (y j) * (q j).eval (x i))
    (degree : ∀ i, (p i).natDegree ≤ d)
    {r i : ι} {b : κ} (row : Recurs x A r) (col : Recurs y B b)
    (j : κ) (nz : Z (A i) (B b) ≠ 0) :
    Z (A i) (B j) * Z (A r) (B b) = Z (A i) (B b) * Z (A r) (B j) := by
  classical
  obtain ⟨s,size,inj,hs⟩ := col.copies (d+1)
  refine separate_at x y p q (fun k l => Z (A k) (B l)) fac b j r s inj ?_ ?_ ?_ i nz
  · intro k
    apply degree_le_natDegree.trans_lt
    rw [size]
    exact_mod_cast Nat.lt_succ_of_le (degree k)
  · intro k l hl
    rw [show B l = B b from hs l hl]
  · apply Set.Infinite.mono _ row
    exact Set.image_mono fun k h => by
      change A k = A r at h
      simp only [Set.mem_ofPred_eq,h,and_self]

/-- With two recurring rows and one recurring column, every fourth
entry is covered, including zero-area pairs. The other column need
not recur. No degree bound on the column polynomials is used. -/
theorem uncross
    (fac : ∀ i j, Z (A i) (B j) = (p i).eval (y j) * (q j).eval (x i))
    (degree : ∀ i, (p i).natDegree ≤ d)
    {r i : ι} {b : κ} (row : Recurs x A r) (other : Recurs x A i) (col : Recurs y B b)
    (j : κ) :
    Z (A i) (B j) * Z (A r) (B b) = Z (A i) (B b) * Z (A r) (B j) := by
  classical
  by_cases z : Z (A i) (B b) = 0
  · by_cases w : Z (A r) (B b) = 0
    · rw [w,z,mul_zero,zero_mul]
    simpa only [mul_comm] using (cross_at fac degree other col j w).symm
  exact cross_at fac degree row col j z

/-- The area of a sum of dilates of two planar bodies has this
quadratic form. A single recurring scale on each side suffices.
Other scales may be singletons. Zero scales are allowed. -/
theorem quadratic_scales {a : ι → ℝ} {b : κ → ℝ} {U V M : ℝ} {e : ℕ}
    (hu : 0 < U) (hv : 0 < V) (hm : 0 ≤ M) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (fac : ∀ i j, U * a i ^ 2 + M * a i * b j + V * b j ^ 2 =
      (p i).eval (y j) * (q j).eval (x i))
    (dp : ∀ i, (p i).natDegree ≤ d) (dq : ∀ j, (q j).natDegree ≤ e)
    {r : ι} {s : κ} (row : Recurs x a r) (col : Recurs y b s) :
    (∀ i, a i = a r) ∨ ∀ j, b j = b s := by
  classical
  by_cases h : ∀ i, a i = a r
  · exact Or.inl h
  obtain ⟨i,hi⟩ := not_forall.mp h
  right
  intro j
  by_contra hj
  let G (u v : ℝ) := U*u^2 + M*u*v + V*v^2
  have pos {u v : ℝ} (pu : 0 < u) (pv : 0 ≤ v) : G u v ≠ 0 :=
    (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (mul_pos hu (pow_pos pu _)) (mul_nonneg (mul_nonneg hm pu.le) pv))
      (mul_nonneg hv.le (sq_nonneg _))).ne'
  have eq : G (a i) (b j) * G (a r) (b s) = G (a i) (b s) * G (a r) (b j) := by
    rcases (ha i).eq_or_lt with z|lt
    · have pr : 0 < a r := lt_of_le_of_ne (ha r) (z.symm ▸ hi)
      have flip : ∀ k l, G (a l) (b k) = (q k).eval (x l) * (p l).eval (y k) :=
        fun k l => (fac l k).trans (mul_comm _ _)
      rw [mul_comm (G (a i) (b s))]
      exact cross_at (Z := fun u v => G v u) flip dq col row i (pos pr (hb j))
    exact cross_at (Z := G) fac dp row col j (pos lt (hb s))
  have sp {m n : ℝ} (l : 0 ≤ m) (r : 0 ≤ n) (ne : m ≠ n) : 0 < m+n := by
    rcases l.eq_or_lt with z|p
    · exact add_pos_of_nonneg_of_pos l (lt_of_le_of_ne r (z.symm ▸ ne))
    exact add_pos_of_pos_of_nonneg p r
  have coeff : 0 < U*V*(a i + a r)*(b j + b s) + U*M*a i*a r + V*M*b j*b s :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (mul_pos (mul_pos (mul_pos hu hv) (sp (ha i) (ha r) hi)) (sp (hb j) (hb s) hj))
      (mul_nonneg (mul_nonneg (mul_nonneg hu.le hm) (ha i)) (ha r)))
      (mul_nonneg (mul_nonneg (mul_nonneg hv.le hm) (hb j)) (hb s))
  apply mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hi) (sub_ne_zero.mpr (Ne.symm hj))) coeff.ne'
  dsimp only [G] at eq
  linear_combination eq

end Grids

/-- The diagonal covariance identity for a pair of parallelograms
forces the two length differences in this direction to have zero product. -/
theorem axis {x y u v : ℝ}
    (h : (x+u)^2 + (y+v)^2 = (x+v)^2 + (y+u)^2) :
    x = y ∨ u = v := by
  have e : (x-y)*(u-v) = 0 := by linear_combination h / 2
  simpa only [sub_eq_zero] using mul_eq_zero.mp e

end Matheron.Contact
