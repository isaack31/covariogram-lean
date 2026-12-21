import GridRecursion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! A segment can be read from two characters. The exceptional slopes
are tested at an arbitrary point of a transverse line, so a common zero
at the origin does not require division. -/
open Set
noncomputable section
namespace Matheron.Boundary
variable {n : ℕ} {S : Set ℂ}

private def periods (j : ℕ) : ℂ := (↑(j+1) : ℂ) * (2 * Real.pi * Complex.I)

private theorem periods_injective : Function.Injective periods := by
  intro i j eq
  have np : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have h := mul_right_cancel₀ np (show (↑(i+1) : ℂ) * _ = (↑(j+1) : ℂ) * _ from eq)
  exact Nat.succ.inj (Nat.cast_injective h)

def slopeSum (F : Fin n → ℂ → ℂ) (s z : ℂ) := ∑ i : Fin n, s ^ (i : ℕ) * F i z

/-- A common arithmetic progression of zeros with variable spacing.
The values at exceptional slopes, including zero projections, are unrestricted. -/
theorem countable_period_coordinates {u : ℂ → ℂ} {F : Fin n → ℂ → ℂ}
    (hf : ∀ i, Differentiable ℂ (F i)) (nz : ∃ s z, slopeSum F s z ≠ 0)
    (period : ∀ s ∈ S, ∀ z, z * u s ≠ 0 → Complex.exp (z * u s) = 1 →
      slopeSum F s z = 0) : (u '' S).Countable := by
  obtain ⟨s₀,z₀,nonzero⟩ := nz
  have atPoint : Differentiable ℂ (fun s => slopeSum F s z₀) := by
    unfold slopeSum
    apply Differentiable.fun_sum
    intro i _
    fun_prop
  let G (i : Fin n) (z _ : ℂ) := F i z
  have hol (i) : GridEntire (G i) := by
    refine ⟨fun _ => hf i,fun _ => differentiable_const _,fun c => ?_⟩
    exact (hf i).comp ((differentiable_const c).mul differentiable_id)
  have ex := (grid_countable atPoint ⟨s₀,nonzero⟩).image u
  have few := countable_gridScales (countable_range periods) G hol
  refine (ex.union ((few.image fun t => t⁻¹).insert 0)).mono ?_
  rintro _ ⟨s,hs,rfl⟩
  by_cases bad : slopeSum F s z₀ = 0
  · exact .inl ⟨s,bad,rfl⟩
  right
  by_cases hu : u s = 0
  · exact .inl hu
  refine .inr ⟨(u s)⁻¹,⟨fun i => s ^ (i : ℕ),⟨z₀,bad⟩,?_⟩,inv_inv _⟩
  apply (infinite_range_of_injective periods_injective).mono
  rintro _ ⟨j,rfl⟩
  refine ⟨⟨j,rfl⟩,period s hs _ ?_ ?_⟩
  · rw [inv_mul_cancel_right₀ hu]
    exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero j)
      (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  rw [inv_mul_cancel_right₀ hu,periods,Complex.exp_nat_mul_two_pi_mul_I]
end Matheron.Boundary
