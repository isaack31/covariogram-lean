import TwoScales
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! Common leading forms on a family of slopes. -/
open Polynomial Set Filter
open scoped Topology
namespace Matheron.Edge

/-- Only powers up to d+1 are needed. Eliminate one value at a time
by subtracting a multiple of the preceding polynomial. -/
theorem power_rigidity {F : Type*} [Field F] {S : Set F} (inf : S.Infinite)
    (P : ℕ → F[X]) (u : F → F) (d : ℕ)
    (deg : ∀ k ≤ d+1, (P k).natDegree ≤ d)
    (nz : ∀ x ∈ S, (P 0).eval x ≠ 0)
    (val : ∀ k ≤ d+1, ∀ x ∈ S, (P k).eval x = (P 0).eval x * u x ^ k) :
    ∃ c : F, P 1 = C c * P 0 := by
  classical
  have step (s : Finset F) (k : ℕ) (size : k + s.card ≤ d+1) :
      ∃ Q : F[X], Q.natDegree ≤ d ∧ ∀ x ∈ S, Q.eval x =
        (P 0).eval x * u x ^ k * ∏ j ∈ s, (u x - u j) := by
    induction s using Finset.induction_on generalizing k with
    | empty =>
      simp only [Finset.card_empty,Nat.add_zero] at size
      exact ⟨P k,deg k size,fun x hx => by simpa using val k size x hx⟩
    | @insert j s hj ih =>
      rw [Finset.card_insert_of_notMem hj] at size
      obtain ⟨A,da,ea⟩ := ih (k+1) (by omega)
      obtain ⟨B,db,eb⟩ := ih k (by omega)
      refine ⟨A - C (u j)*B, (natDegree_sub_le _ _).trans
        (max_le da ((natDegree_C_mul_le _ _).trans db)),fun x hx => ?_⟩
      rw [eval_sub,eval_mul,eval_C,ea x hx,eb x hx,Finset.prod_insert hj,pow_succ]
      ring
  obtain ⟨s,sub,card⟩ := inf.exists_subset_card_eq (d+1)
  obtain ⟨Q,dq,eq⟩ := step s 0 (by omega)
  have zero : Q = 0 := by
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero s
    · apply degree_le_natDegree.trans_lt
      rw [card]; exact_mod_cast Nat.lt_succ_of_le dq
    · intro j hj
      rw [eq j (sub hj),Finset.prod_eq_zero (f := fun t => u j - u t) hj (sub_self _),mul_zero]
  apply finite_slope_quotient _ _ inf nz
  refine (s.finite_toSet.image u).subset ?_
  rintro _ ⟨x,hx,rfl⟩
  have prod := eq x hx
  rw [zero,eval_zero,pow_zero,mul_one] at prod
  obtain ⟨j,hj,h⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp prod.symm).resolve_left (nz x hx))
  refine ⟨j,hj,?_⟩
  change u j = (P 1).eval x / (P 0).eval x
  rw [val 1 (by omega) x hx,pow_one,← sub_eq_zero.mp h,mul_div_cancel_left₀ _ (nz x hx)]

/-- After one-variable factorization, even a slope-dependent exponential
cannot survive the uniform degree bound. Equality extends as a polynomial
identity to all slopes, including the zeros of the normalizer. -/
theorem leading_separation {S : Set ℂ} (inf : S.Infinite)
    (P : ℂ → ℂ[X]) (F a : ℂ → ℂ) (d : ℕ)
    (deg : ∀ z, (P z).natDegree ≤ d)
    (nz : ∀ x ∈ S, (P 0).eval x ≠ 0)
    (norm : F 0 = 1) (cont : ContinuousAt F 0)
    (rep : ∀ x ∈ S, ∀ z, (P z).eval x = (P 0).eval x * F z * Complex.exp (a x * z)) :
    ∃ Q : ℂ → ℂ, Q 0 = 1 ∧ ∀ z, P z = C (Q z) * P 0 := by
  obtain ⟨y,hy⟩ := inf.nonempty
  have good : ∀ᶠ z : ℂ in 𝓝 0, ∀ k ≤ d+1, F ((k:ℂ)*z) ≠ 0 := by
    have nonzero := cont.eventually_ne (show F 0 ≠ 0 by rw [norm]; exact one_ne_zero)
    have one (k : ℕ) : ∀ᶠ z : ℂ in 𝓝 0, F ((k:ℂ)*z) ≠ 0 := by
      have lim : Tendsto (fun z : ℂ => (k:ℂ)*z) (𝓝 0) (𝓝 0) := by
        simpa using (show ContinuousAt (fun z : ℂ => (k:ℂ)*z) 0 by fun_prop).tendsto
      exact lim.eventually nonzero
    filter_upwards [(eventually_all_finset (Finset.range (d+2))).mpr (fun k _ => one k)]
      with z hz k hk
    exact hz k (Finset.mem_range.mpr (by omega))
  have same (x : ℂ) (hx : x ∈ S) : ∀ z : ℂ, Complex.exp (a x*z) = Complex.exp (a y*z) := by
    have ent (v : ℂ) : AnalyticOnNhd ℂ (fun z : ℂ => Complex.exp (a v*z)) univ :=
      fun z _ => (show AnalyticAt ℂ (fun t => a v*t) z from analyticAt_const.mul analyticAt_id).cexp'
    suffices ev : (fun z => Complex.exp (a x*z)) =ᶠ[𝓝 (0:ℂ)] (fun z => Complex.exp (a y*z)) from
      fun z => (ent x).eqOn_of_preconnected_of_eventuallyEq (ent y)
        isPreconnected_univ (mem_univ (0:ℂ)) ev (mem_univ z)
    filter_upwards [good] with z hz
    let B (k : ℕ) := C (F ((k:ℂ)*z))⁻¹ * P ((k:ℂ)*z)
    have b0 : B 0 = P 0 := by simp [B,norm]
    have val (k : ℕ) (hk : k ≤ d+1) (w : ℂ) (hw : w ∈ S) :
        (B k).eval w = (B 0).eval w * Complex.exp (a w*z) ^ k := by
      rw [b0]
      unfold B
      rw [eval_mul,eval_C,rep w hw,← Complex.exp_nat_mul,
        show (k:ℂ)*(a w*z) = a w*((k:ℂ)*z) by ring]
      have h := hz k hk
      field_simp
    obtain ⟨c,eq⟩ := power_rigidity inf B (fun w => Complex.exp (a w*z)) d
      (fun _ _ => (natDegree_C_mul_le _ _).trans (deg _)) (by rw [b0]; exact nz) val
    have at_slope (w : ℂ) (hw : w ∈ S) : Complex.exp (a w*z) = c := by
      have e := val 1 (by omega) w hw
      rw [eq,eval_mul,eval_C,pow_one,b0,mul_comm c] at e
      exact mul_left_cancel₀ (nz w hw) e.symm
    exact (at_slope x hx).trans (at_slope y hy).symm
  refine ⟨fun z => F z * Complex.exp (a y*z),by simp [norm],fun z => ?_⟩
  apply eq_of_infinite_eval_eq _ _ (inf.mono ?_)
  intro x hx
  change (P z).eval x = (C (F z * Complex.exp (a y*z)) * P 0).eval x
  rw [eval_mul,eval_C,rep x hx,same x hx]
  ring

end Matheron.Edge
