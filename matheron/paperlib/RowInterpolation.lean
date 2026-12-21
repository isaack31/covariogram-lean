import RowTube

/-! Interpolate at d+1 nodes which all use the same horizontal scale.
The growth loss is a fixed power of the transverse parameter. -/
open Set Filter Polynomial
open scoped Topology Real
noncomputable section
namespace Matheron.Boundary
variable {P : ℂ → ℂ[X]} {d : ℕ}

private def rowNode (j : ℕ) := (j:ℝ)+1

private theorem nodes (d : ℕ) :
    ∃ B : ℝ, ∀ (T M : ℝ), 0 ≤ T → 0 ≤ M → ∀ p : ℂ[X], p.natDegree = d →
      (∀ j ∈ Finset.range (d+1), ‖p.eval ((rowNode j*T^2:ℝ):ℂ)‖ ≤ M * (rowNode j*T^2)^d) →
      ‖p.eval 0‖ ≤ B*T^(2*d) * M := by
  let S := Finset.range (d+1)
  let x (j : ℕ) : ℂ := rowNode j
  let L (j : ℕ) := (Lagrange.basis S x j).eval 0
  have inj : InjOn x S := (show Function.Injective x from fun i j h =>
    Nat.cast_injective (add_right_cancel (Complex.ofReal_injective h))).injOn
  refine ⟨∑ j ∈ S, (rowNode j)^d * ‖L j‖,fun T M _ _ p deg bound => ?_⟩
  let q := p.comp (C ((T^2:ℝ):ℂ) * X)
  have le : q.natDegree ≤ d := by
    unfold q
    rw [natDegree_comp,deg]
    exact (Nat.mul_le_mul_left d ((natDegree_C_mul_le _ _).trans_eq natDegree_X)).trans_eq (Nat.mul_one d)
  have sm : q.degree < ↑S.card := by
    apply degree_le_natDegree.trans_lt
    rw [show S.card = d+1 from Finset.card_range _]
    exact_mod_cast Nat.lt_succ_of_le le
  have ev (j : ℕ) : q.eval (x j) = p.eval ((rowNode j*T^2:ℝ):ℂ) := by
    simp [q,x,eval_comp,mul_comm]
  have eq : p.eval 0 = ∑ j ∈ S, p.eval ((rowNode j*T^2:ℝ):ℂ) * L j := by
    have e := congrArg (eval 0) (Lagrange.eq_interpolate inj sm)
    simp only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,ev] at e
    simpa only [q,eval_comp,eval_mul,eval_C,eval_X,mul_zero] using e
  rw [eq,Finset.sum_mul,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right (bound j hj) (norm_nonneg _)).trans_eq ?_
  rw [mul_pow,← pow_mul]
  ring

theorem clearDiscs.upper (clear : clearDiscs P) (deg : ∀ z, (P z).natDegree = d)
    (live : ∀ z, P z ≠ 0) (coef : ∀ j, Differentiable ℂ (fun z => (P z).coeff j))
    {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ‖(P t).eval 0‖ ≤ Real.exp (ε*t) * ‖(P t).leadingCoeff‖ := by
  obtain ⟨B,hB⟩ := nodes d
  have nz (z) : (P z).coeff d ≠ 0 := by
    rw [← deg z,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (live z)
  have small := (isLittleO_pow_exp_pos_mul_atTop (2*d) (half_pos pe)).const_mul_left (2*B)
  have all := (eventually_all_finset (Finset.range (d+1))).mpr (fun j _ =>
    clear.node deg nz coef (half_pos pe) (k := rowNode j) (by unfold rowNode; simp))
  filter_upwards [small.bound zero_lt_one,all,eventually_ge_atTop (0:ℝ)] with t ht ht' pt
  have b : 2*B*t^(2*d) ≤ Real.exp (ε/2*t) := by
    refine (le_abs_self _).trans ?_
    simpa only [one_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using ht
  refine (hB t (2 * Real.exp (ε/2*t) * ‖(P t).leadingCoeff‖) pt (by positivity)
    (P t) (deg _) ht').trans ?_
  calc
    _ = (2*B*t^(2*d)) * Real.exp (ε/2*t) * ‖(P t).leadingCoeff‖ := by ring
    _ ≤ Real.exp (ε/2*t) * Real.exp (ε/2*t) * ‖(P t).leadingCoeff‖ := by gcongr
    _ = _ := by rw [← Real.exp_add,show ε/2*t + ε/2*t = ε*t by ring]

theorem rowExcess.not_clear {ε : ℝ} (h : rowExcess P ε) (pe : 0 < ε)
    (deg : ∀ z, (P z).natDegree = d) (live : ∀ z, P z ≠ 0)
    (coef : ∀ j, Differentiable ℂ (fun z => (P z).coeff j)) :
    ¬ (clearDiscs P ∧ clearDiscs (fun z => P (-z))) := by
  rintro ⟨plus,minus⟩
  rcases h with h|h
  · obtain ⟨t,lt,le⟩ := (h.and_eventually (plus.upper deg live coef pe)).exists
    exact lt.not_ge le
  · have neg := minus.upper (fun z => deg (-z)) (fun z => live (-z))
      (fun j => (coef j).comp (differentiable_id.neg)) pe
    obtain ⟨t,lt,le⟩ := (h.and_eventually neg).exists
    exact lt.not_ge le

end Matheron.Boundary
