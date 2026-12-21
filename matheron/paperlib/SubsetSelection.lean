import InfiniteNewton
import Mathlib.Logic.Equiv.Finset

/-! Uniform square bounds and the maximum among all k-element
selections of a sequence in order of decreasing modulus. -/
open Finset
noncomputable section
namespace Matheron.Contact

theorem prod_le_initial (r : ℕ → ℝ) (pos : ∀ i, 0 ≤ r i) (dec : Antitone r)
    (F : Finset ℕ) {k : ℕ} (card : F.card = k) :
    ∏ i ∈ F, r i ≤ ∏ i ∈ range k, r i := by
  subst k
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with hF | ne
    · simp [hF]
    let m := F.max' ne
    have hm : m ∈ F := F.max'_mem ne
    let G := F.erase m
    have sub : G ⊆ range m := by
      intro i hi
      obtain ⟨neq,mem⟩ := mem_erase.mp hi
      exact mem_range.mpr (lt_of_le_of_ne (le_max' F i mem) neq)
    have bound : G.card ≤ m := by simpa using card_le_card sub
    have prior := ih G (erase_ssubset hm)
    have size : F.card = G.card + 1 := (card_erase_add_one hm).symm
    rw [size,prod_range_succ,← prod_erase_mul _ r hm]
    exact mul_le_mul prior (dec bound) (pos m) (prod_nonneg fun i _ => pos i)

theorem selection_square {b : ℕ → ℂ} (k : ℕ) (hs : Summable (fun i => ‖b i‖ ^ 2)) :
    Summable (fun S : Finset ℕ => ‖selection b k S‖ ^ 2) ∧
      (∑' S : Finset ℕ, ‖selection b k S‖ ^ 2) ≤ Real.exp (∑' i, ‖b i‖ ^ 2) := by
  let a := fun i => ‖b i‖ ^ 2
  have pos (i : ℕ) : 0 ≤ a i := sq_nonneg _
  have bound (T : Finset (Finset ℕ)) :
      ∑ S ∈ T, ‖selection b k S‖ ^ 2 ≤ Real.exp (∑' i, a i) := by
    let U := T.biUnion id
    have sub : T ⊆ U.powerset := fun S hS =>
      mem_powerset.mpr (subset_biUnion_of_mem id hS)
    calc
      _ ≤ ∑ S ∈ T, ∏ i ∈ S, a i := by
        apply sum_le_sum
        intro S _
        by_cases h : S.card = k
        · simp [selection,h,norm_prod,a,prod_pow]
        · simpa [selection,h] using prod_nonneg (s := S) fun i _ => pos i
      _ ≤ ∑ S ∈ U.powerset, ∏ i ∈ S, a i :=
        sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => prod_nonneg fun i _ => pos i
      _ = ∏ i ∈ U, (1 + a i) := (prod_one_add _).symm
      _ ≤ Real.exp (∑ i ∈ U, a i) := Real.prod_one_add_le_exp_sum _ pos
      _ ≤ _ := Real.exp_le_exp.mpr (hs.sum_le_tsum U (fun i _ => pos i))
  have h := summable_of_sum_le (f := fun S => ‖selection b k S‖ ^ 2)
    (fun _ => sq_nonneg _) bound
  exact ⟨h,h.tsum_le_of_sum_le bound⟩

def enumSelections : ℕ ≃ Finset ℕ := (Denumerable.eqv (Finset ℕ)).symm

end Matheron.Contact
