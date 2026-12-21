import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A logarithm of a polynomial on a real segment, lifted from zero
at the initial endpoint, has imaginary part bounded in terms of the
degree. Count the crossings of the imaginary axis. -/
open Set Polynomial
open scoped Real ComplexConjugate
noncomputable section
namespace Matheron.Boundary

theorem polynomial_log_angle {p : ℂ[X]} {L : ℝ → ℂ} {d : ℕ}
    (deg : p.natDegree ≤ d) (cl : ContinuousOn L (Icc 0 1)) (zero : L 0 = 0)
    (eq : ∀ t ∈ Icc (0:ℝ) 1, Complex.exp (L t) = p.eval (t:ℂ)) :
    |(L 1).im| ≤ (d+1:ℝ)*π := by
  let B := p + p.map (starRingEnd ℂ)
  have re (t : ℝ) : B.eval (t:ℂ) = ((2*(p.eval (t:ℂ)).re : ℝ):ℂ) := by
    have h := eval_map_apply (p := p) (starRingEnd ℂ) (t:ℂ)
    rw [Complex.conj_ofReal] at h
    unfold B
    rw [eval_add,h,Complex.add_conj]
  have bd : B.natDegree ≤ d := natDegree_add_le_of_degree_le deg (natDegree_map_le.trans deg)
  by_contra! large
  let a (j : Fin (d+1)) := (j.val:ℝ)*π + π/2
  have ci : ContinuousOn (fun t => |(L t).im|) (Icc 0 1) :=
    (Complex.continuous_im.comp_continuousOn cl).abs
  have hit (j : Fin (d+1)) : ∃ t ∈ Icc (0:ℝ) 1, |(L t).im| = a j := by
    refine intermediate_value_Icc zero_le_one ci ?_
    have le : (j.val:ℝ) ≤ d := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    refine ⟨by simp [zero,a]; positivity,?_⟩
    unfold a
    linarith only [mul_le_mul_of_nonneg_right le Real.pi_pos.le,large,Real.pi_pos]
  choose t ht he using hit
  have inj : Function.Injective (fun j => (t j : ℂ)) := by
    intro i j h
    have same := Complex.ofReal_injective h
    have e : a i = a j := by rw [← he,← he,same]
    exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ Real.pi_pos.ne' (add_right_cancel e)))
  have root (j : Fin (d+1)) : B.eval (t j : ℂ) = 0 := by
    rw [re,← eq _ (ht j),Complex.exp_re,← Real.cos_abs,he]
    simp [a,Real.cos_add,Real.sin_nat_mul_pi]
  have vanish := B.eq_zero_of_natDegree_lt_card_of_eval_eq_zero inj root
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_of_le bd)
  have bad := re 0
  rw [vanish,Polynomial.eval_zero,← eq 0 (left_mem_Icc.mpr zero_le_one),zero,Complex.exp_zero] at bad
  norm_num at bad

end Matheron.Boundary
