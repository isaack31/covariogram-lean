import GridPivot
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! Countability by column elimination. No ordering or prescribed
arguments of the zeros are required. -/
open Set
noncomputable section
namespace Matheron.Boundary
variable {n : ℕ} {S : Set ℂ}

private def combinations (F : Fin n → ℂ → ℂ → ℂ) (a : Fin n → ℂ) (z t : ℂ) :=
  ∑ i, a i * F i z t

private theorem next_combination (F : Fin (n+1) → ℂ → ℂ → ℂ)
    (a : Fin (n+1) → ℂ) {c t : ℂ} (van : combinations F a (c*t) t = 0) (z : ℂ) :
    combinations (fun i : Fin n => pivotAt (F 0) (F i.succ) c)
      (fun i => a i.succ) z t = F 0 (c*t) t * combinations F a z t := by
  have eq : combinations (fun i => pivotAt (F 0) (F i) c) a z t =
      F 0 (c*t) t * combinations F a z t - F 0 z t * combinations F a (c*t) t := by
    unfold combinations
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold pivotAt
    ring
  rw [van,mul_zero,sub_zero] at eq
  rw [← eq,combinations,combinations,Fin.sum_univ_succ (n := n)]
  simp only [pivotAt,sub_self,mul_zero,zero_add]

def gridScales (S : Set ℂ) (F : Fin n → ℂ → ℂ → ℂ) : Set ℂ :=
  {t | ∃ a : Fin n → ℂ, (∃ z, (∑ i, a i * F i z t) ≠ 0) ∧
    {c | c ∈ S ∧ (∑ i, a i * F i (c*t) t) = 0}.Infinite}

theorem countable_gridScales (cs : S.Countable)
    (F : Fin n → ℂ → ℂ → ℂ) (hf : ∀ i, GridEntire (F i)) :
    (gridScales S F).Countable := by
  induction n with
  | zero =>
    simp [gridScales]
  | succ n ih =>
    by_cases zero : ∀ z t, F 0 z t = 0
    · refine (ih (fun i => F i.succ) (fun i => hf i.succ)).mono ?_
      rintro t ⟨a,ok,many⟩
      refine ⟨fun i => a i.succ,?_,?_⟩
      · simpa only [Fin.sum_univ_succ,zero,mul_zero,zero_add] using ok
      simpa only [Fin.sum_univ_succ,zero,mul_zero,zero_add] using many
    let C := {c | c ∈ S ∧ ∃ t, F 0 (c*t) t ≠ 0}
    have few : C.Countable := cs.mono fun _ h => h.1
    let G (c : ℂ) (i : Fin n) := pivotAt (F 0) (F i.succ) c
    have exc := few.biUnion fun c hc =>
      (grid_countable ((hf 0).diag c) hc.2).union
        (ih (G c) (fun i => (hf 0).pivot (hf i.succ) c))
    apply exc.mono
    rintro t ⟨a,ok,many⟩
    obtain ⟨c,⟨hc,van⟩,good⟩ := many.exists_notMem_finite ((hf 0).pivots zero)
    have mem : c ∈ C := by
      refine ⟨hc,?_⟩
      by_contra! h
      exact good h
    refine mem_biUnion mem ?_
    by_cases bad : F 0 (c*t) t = 0
    · exact .inl bad
    right
    refine ⟨fun i => a i.succ,?_,many.mono ?_⟩
    · obtain ⟨z,hz⟩ := ok
      exact ⟨z,(next_combination F a (c := c) (t := t) van z).trans_ne
        (mul_ne_zero bad hz)⟩
    rintro d ⟨hd,hv⟩
    refine ⟨hd,(next_combination F a (c := c) (t := t) van (d*t)).trans ?_⟩
    exact mul_eq_zero_of_right _ hv

end Matheron.Boundary
