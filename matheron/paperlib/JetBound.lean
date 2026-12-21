import ChartLeading
import FiniteRays

/-! On real axes each leading jet is controlled by its own factor.
Only finitely many shifts, fixed before the evaluation point, occur. -/
open Set Polynomial
open scoped RealInnerProductSpace
noncomputable section
namespace Matheron.Liu
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
variable {g : V → ℂ} {m : V} {d : ℕ}

theorem ShiftBound.recenter (sh : ShiftBound g) (q : E) : ShiftBound (recentered g q) := by
  obtain ⟨A,ax,bd⟩ := sh
  refine ⟨A - tiltRate q,fun x => ?_,fun v => ?_⟩
  · change g (axis x) * Complex.exp (-(⟪x,q⟫ : ℂ)) = ↑(Real.exp (A x - ⟪x,q⟫))
    rw [ax,Complex.ofReal_exp,Complex.ofReal_exp,← Complex.exp_add,Complex.ofReal_sub,sub_eq_add_neg]
  · obtain ⟨C,h⟩ := bd v
    refine ⟨C - ⟪v,q⟫,fun x => ?_⟩
    change A (v+x) - ⟪v+x,q⟫ ≤ C - ⟪v,q⟫ + (A x - ⟪x,q⟫)
    rw [inner_add_left]
    linarith only [h x]

theorem interpolate_jet (ag : Along g m d) (v : V) :
    reversedJet g m d 0 v =
      ∑ j ∈ Finset.range (d+1), g (v + (j:ℂ) • m) *
        (Lagrange.basis (Finset.range (d+1)) (Nat.cast : ℕ → ℂ) j).coeff d := by
  let p := ∑ k ∈ Finset.range (d+1), C ((k.factorial:ℂ)⁻¹ * lineJet g k m v) * X^k
  have sm : p.degree < ↑(Finset.range (d+1)).card := by
    refine degree_le_natDegree.trans_lt ?_
    have le : p.natDegree ≤ d := natDegree_sum_le_of_forall_le _ _ fun k hk =>
      (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le k).trans
        (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    rw [Finset.card_range]
    exact_mod_cast Nat.lt_succ_of_le le
  have ev (j : ℕ) : p.eval (j:ℂ) = g (v + (j:ℂ) • m) := by
    rw [ag]
    simp only [p,eval_finsetSum,eval_C_mul,eval_pow,eval_X]
  have lead : p.coeff d = reversedJet g m d 0 v := by
    simp only [p,finsetSum_coeff,coeff_C_mul,coeff_X_pow,reversedJet_zero]
    simp [mul_ite]
  have inj : InjOn (Nat.cast : ℕ → ℂ) (Finset.range (d+1) : Set ℕ) := Nat.cast_injective.injOn
  rw [← lead,Lagrange.eq_interpolate inj sm]
  simp only [Lagrange.interpolate_apply,finsetSum_coeff,coeff_C_mul,ev]

theorem Along.jet_bound (ag : Along g m d) (real : ∃ v, m = axis v) (sh : ShiftBound g) :
    ∃ B : ℝ, ∀ x : E, ‖reversedJet g m d 0 (axis x)‖ ≤ Real.exp B * ‖g (axis x)‖ := by
  obtain ⟨u,rfl⟩ := real
  obtain ⟨A,ax,bd⟩ := sh
  choose b bound using fun j : ℕ => bd ((j:ℝ) • u)
  let L (j : ℕ) := (Lagrange.basis (Finset.range (d+1)) (Nat.cast : ℕ → ℂ) j).coeff d
  let B := ∑ j ∈ Finset.range (d+1), Real.exp (b j) * ‖L j‖
  refine ⟨B,fun x => ?_⟩
  rw [interpolate_jet ag]
  refine (norm_sum_le _ _).trans (le_trans (b := B * ‖g (axis x)‖) ?_
    (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp B)) (norm_nonneg _)))
  unfold B
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul,← Complex.ofReal_natCast,axis_scale,add_comm,← map_add,ax,ax,
    Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have le := Real.exp_le_exp.mpr (bound j x)
  rw [Real.exp_add] at le
  exact (mul_le_mul_of_nonneg_right le (norm_nonneg (L j))).trans_eq (mul_right_comm _ _ _)

end Matheron.Liu
