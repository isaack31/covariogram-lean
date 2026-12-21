import ChartLeading
import RimLimits

/-! Interpolate after dividing at finitely many regular shifts. This gives
one polynomial for all horizontal parameters, including the exceptional
ones where division at a fixed vertical parameter could fail. -/
open Set Filter Polynomial
open scoped Topology
noncomputable section
namespace Matheron.Boundary

theorem interpolate_rows {F : ℝ → ℂ → ℂ → ℂ} {d : ℕ} {S : Set ℂ}
    (inf : S.Infinite)
    (rows : ∀ t z, ∃ p : ℂ[X], p.natDegree ≤ d ∧ ∀ s, F t s z = p.eval s)
    (reg : ∀ s ∈ S, ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ z, Tendsto (fun t => F t s z) atTop (𝓝 (f z))) :
    ∃ P : ℂ → ℂ[X], (∀ z, (P z).natDegree ≤ d) ∧
      (∀ j, Differentiable ℂ (fun z => (P z).coeff j)) ∧
      ∀ s z, Tendsto (fun t => F t s z) atTop (𝓝 ((P z).eval s)) := by
  classical
  obtain ⟨B,sub,card⟩ := inf.exists_subset_card_eq (d+1)
  have pick (s : ℂ) : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (s ∈ B → ∀ z, Tendsto (fun t => F t s z) atTop (𝓝 (f z))) := by
    by_cases h : s ∈ B
    · obtain ⟨f,df,lim⟩ := reg s (sub h)
      exact ⟨f,df,fun _ => lim⟩
    exact ⟨fun _ => 0,differentiable_const _,fun hs => (h hs).elim⟩
  choose q dq lq using pick
  let P (z : ℂ) := Lagrange.interpolate B id (fun s => q s z)
  have inj : InjOn (id : ℂ → ℂ) (B : Set ℂ) := Function.injective_id.injOn
  refine ⟨P,fun z => ?_,fun j => ?_,fun s z => ?_⟩
  · by_cases zero : P z = 0
    · simp [zero]
    have lt : (P z).degree < ↑B.card := Lagrange.degree_interpolate_lt _ inj
    rw [← natDegree_lt_iff_degree_lt zero,card] at lt
    omega
  · simp only [P,Lagrange.interpolate_apply,finsetSum_coeff,coeff_C_mul]
    exact Differentiable.fun_sum fun s _ => (dq s).mul_const _
  · have eq (t : ℝ) : F t s z =
        ∑ j ∈ B, F t j z * (Lagrange.basis B id j).eval s := by
      obtain ⟨p,hp,e⟩ := rows t z
      have small : p.degree < ↑B.card := by
        apply degree_le_natDegree.trans_lt
        rw [card]
        exact_mod_cast Nat.lt_succ_of_le hp
      simp only [e]
      simpa only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,id] using
        congrArg (eval s) (Lagrange.eq_interpolate inj small)
    simp only [P,Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C]
    exact (tendsto_finsetSum B fun j hj => (lq j hj z).mul_const
      ((Lagrange.basis B id j).eval s)).congr (fun t => (eq t).symm)

end Matheron.Boundary
