import LeadingForms
import Mathlib.Analysis.Analytic.Order

open Polynomial Set
namespace Matheron.Edge

/-- At each possible zero, a lower multiplicity bound on infinitely many
slopes extends by interpolation. Only countably many exceptions remain. -/
theorem generic_orders {S W : Set ℂ} (many : ¬ S.Countable) (count : W.Countable)
    (P : ℂ → ℂ[X]) (Q : ℂ → ℂ → ℂ) (d : ℕ)
    (deg : ∀ z, (P z).natDegree ≤ d)
    (nz : ∀ x ∈ S, (P 0).eval x ≠ 0)
    (an : ∀ x ∈ S, ∀ w, AnalyticAt ℂ (Q x) w)
    (zeros : ∀ x ∈ S, ∀ w, Q x w = 0 → w ∈ W)
    (rep : ∀ x ∈ S, ∀ z, (P z).eval x = (P 0).eval x * Q x z) :
    ∃ T ⊆ S, T.Infinite ∧ ∀ x ∈ T, ∀ y ∈ T, ∀ w,
      analyticOrderAt (Q x) w = analyticOrderAt (Q y) w := by
  classical
  let A (w : ℂ) (n : ℕ) := {x ∈ S | ↑n ≤ analyticOrderAt (Q x) w}
  have extend (w : ℂ) (n : ℕ) (inf : (A w n).Infinite) (x : ℂ) (hx : x ∈ S) :
      ↑n ≤ analyticOrderAt (Q x) w := by
    obtain ⟨s,sub,card⟩ := inf.exists_subset_card_eq (d+1)
    let B (j : ℂ) := (fun _ : ℂ => (P 0).eval j * (Lagrange.basis s id j).eval x) * Q j
    have e : (fun _ : ℂ => (P 0).eval x) * Q x = ∑ j ∈ s, B j := by
      funext z
      rw [Pi.mul_apply,← rep x hx,Finset.sum_apply]
      have small : (P z).natDegree < s.card := card.symm ▸ Nat.lt_succ_of_le (deg z)
      have inj : Set.InjOn (id : ℂ → ℂ) ↑s := Function.injective_id.injOn
      have interp := congrArg (eval x) (Lagrange.eq_interpolate inj (show (P z).degree < (s.card : WithBot ℕ) from degree_le_natDegree.trans_lt (by exact_mod_cast small)))
      rw [Lagrange.interpolate_apply,eval_finsetSum] at interp
      rw [interp]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [B,Pi.mul_apply,eval_mul,eval_C,id]
      rw [rep j (sub hj).1 z]
      ring
    have bound (t : Finset ℂ) (ht : t ⊆ s) : ↑n ≤ analyticOrderAt (∑ j ∈ t, B j) w := by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert j t hj ih =>
        rw [Finset.sum_insert hj]
        obtain ⟨hj',ht'⟩ := Finset.insert_subset_iff.mp ht
        refine (le_min ?_ (ih ht')).trans le_analyticOrderAt_add
        unfold B
        rw [analyticOrderAt_const_mul ((an j (sub hj').1) w)]
        split
        · exact le_top
        · exact (sub hj').2
    have h := bound s (by rfl)
    rwa [← e,analyticOrderAt_const_mul ((an x hx) w),ite_eq_right (nz x hx)] at h
  let E (w : ℂ) (n : ℕ) := if (A w n).Finite then A w n else ∅
  let U := ⋃ w ∈ W, ⋃ n, E w n
  have small : U.Countable := by
    refine count.biUnion fun w _ => Set.countable_iUnion fun n => ?_
    unfold E
    split
    · exact Set.Finite.countable (by assumption)
    · exact countable_empty
  have inf : (S \ U).Infinite := by
    intro fin
    exact many ((fin.countable.union small).mono fun x hx =>
      or_iff_not_imp_right.mpr fun h => ⟨hx,h⟩)
  have transfer (w : ℂ) (hw : w ∈ W) (n : ℕ) (x : ℂ) (hx : x ∈ S \ U)
      (y : ℂ) (hy : y ∈ S \ U) (h : ↑n ≤ analyticOrderAt (Q x) w) :
      ↑n ≤ analyticOrderAt (Q y) w := by
    refine extend w n (fun fin => hx.2 ?_) y hy.1
    exact mem_iUnion₂.mpr ⟨w,hw,mem_iUnion.mpr ⟨n,by unfold E; rw [ite_eq_left fin]; exact ⟨hx.1,h⟩⟩⟩
  refine ⟨_,sdiff_subset,inf,fun x hx y hy w => ?_⟩
  by_cases hw : w ∈ W
  · exact ENat.eq_of_forall_natCast_le_iff fun n =>
      ⟨transfer w hw n x hx y hy,transfer w hw n y hy x hx⟩
  · have off (t : ℂ) (ht : t ∈ S) : analyticOrderAt (Q t) w = 0 :=
      analyticOrderAt_eq_zero.mpr (.inr fun h => hw (zeros t ht w h))
    exact (off x hx.1).trans (off y hy.1).symm

end Matheron.Edge
