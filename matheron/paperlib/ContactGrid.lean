import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open Polynomial

namespace Matheron.Contact

variable {ι κ : Type*} [DecidableEq κ]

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
  have globalEq : C (Z row base) * N = C (Z row col) * D := by
    apply eq_of_infinite_eval_eq
    refine repeatRow.mono ?_
    rintro _ ⟨k, ⟨hb, hc⟩, rfl⟩
    change eval (x k) _ = eval (x k) _
    rw [eval_mul (q := D), eval_C, eval_mul (q := N), eval_C, ← hb, ← hc]
    exact (clear k).symm
  have ev := congrArg (eval (x i)) globalEq
  rw [eval_mul (q := D), eval_C, eval_mul (q := N), eval_C] at ev
  have ne : D.eval (x i) ≠ 0 := by
    dsimp only [D]
    rw [eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j hj h => nz i ?_
    rw [← repeatCol i j hj, fac, h, mul_zero]
  apply mul_right_cancel₀ ne
  linear_combination Z row base * clear i + Z i base * ev

/-- The diagonal covariance identity for a pair of parallelograms
forces the two length differences in this direction to have zero product. -/
theorem axis {x y u v : ℝ}
    (h : (x+u)^2 + (y+v)^2 = (x+v)^2 + (y+u)^2) :
    x = y ∨ u = v := by
  have e : (x-y)*(u-v) = 0 := by linear_combination h / 2
  simpa only [sub_eq_zero] using mul_eq_zero.mp e

end Matheron.Contact
