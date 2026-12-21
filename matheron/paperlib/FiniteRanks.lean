import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Card

/-! Rank occurrences, not distinct points. Ties are broken by any
injection on the corresponding finite sublevel. No global selection
measurability is required. -/
open Set
noncomputable section
namespace Matheron.Contact

theorem finite_rank {I : Type*} (r : I → ℝ)
    (fin : ∀ R : ℝ, {i | r i ≤ R}.Finite) :
    ∃ e : I → ℕ, Function.Injective e ∧
      ∀ R, (fin R).toFinset.image e = Finset.range (fin R).toFinset.card := by
  classical
  have tags (R : ℝ) : ∃ t : I → ℕ, Set.InjOn t {i | r i ≤ R} := by
    let S := {i | r i ≤ R}
    let : Fintype S := (fin R).fintype
    let f := Fintype.equivFin S
    refine ⟨fun i => if h : i ∈ S then (f ⟨i,h⟩).val else 0,?_⟩
    intro i hi j hj eq
    dsimp only at eq
    rw [dite_eq_left (show i ∈ S from hi),dite_eq_left (show j ∈ S from hj)] at eq
    exact congrArg Subtype.val (f.injective (Fin.ext eq))
  choose tag inj using tags
  let t (i : I) := tag (r i) i
  let lt (i j : I) := r i < r j ∨ r i = r j ∧ t i < t j
  have irrefl (i : I) : ¬ lt i i := by simp [lt]
  have tr {i j k : I} (a : lt i j) (b : lt j k) : lt i k := by
    rcases a with a | ⟨a,u⟩ <;> rcases b with b | ⟨b,v⟩
    · exact .inl (a.trans b)
    · exact .inl (a.trans_le b.le)
    · exact .inl (a.le.trans_lt b)
    · exact .inr ⟨a.trans b,u.trans v⟩
  let P (i : I) := (fin (r i)).toFinset.filter (fun j => lt j i)
  have mem (i j : I) : i ∈ P j ↔ lt i j := by
    simp only [P,Finset.mem_filter,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
    exact ⟨And.right,fun h => ⟨h.elim le_of_lt (fun q => q.1.le),h⟩⟩
  have inc {i j} (h : lt i j) : (P i).card < (P j).card := by
    apply Finset.card_lt_card
    exact ⟨fun k hk => (mem k j).mpr (tr ((mem k i).mp hk) h),
      fun sub => irrefl i ((mem i i).mp (sub ((mem i j).mpr h)))⟩
  let e (i : I) := (P i).card
  have mono : Function.Injective e := by
    intro i j eq
    change (P i).card = (P j).card at eq
    rcases lt_trichotomy (r i) (r j) with h|h|h
    · exact ((inc (i:=i) (j:=j) (.inl h)).ne eq).elim
    · rcases lt_trichotomy (t i) (t j) with l|l|l
      · exact ((inc (i:=i) (j:=j) (.inr ⟨h,l⟩)).ne eq).elim
      · unfold t at l
        rw [h] at l
        apply inj (r j)
        · exact h.le
        · exact le_refl (r j)
        · exact l
      · exact ((inc (i:=j) (j:=i) (.inr ⟨h.symm,l⟩)).ne eq.symm).elim
    · exact ((inc (i:=j) (j:=i) (.inl h)).ne eq.symm).elim
  refine ⟨e,mono,fun R => Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    have le : r i ≤ R := (fin R).mem_toFinset.mp hi
    apply Finset.mem_range.mpr
    apply Finset.card_lt_card
    refine ⟨?_,fun sub => irrefl i ((mem i i).mp (sub hi))⟩
    intro x hx
    exact (fin R).mem_toFinset.mpr
      (((mem x i).mp hx).elim le_of_lt (fun q => q.1.le) |>.trans le)
  · rw [Finset.card_image_of_injective _ mono,Finset.card_range]

end Matheron.Contact
