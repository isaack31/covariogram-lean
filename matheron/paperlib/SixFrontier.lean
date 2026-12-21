import SharedLine
import SectionVolume
import ClassificationFive

open Set Module
open scoped Pointwise
noncomputable section
namespace Matheron
open Fibre

theorem allDirect_four : AllDirect 4 := by
  intro K L hK hL eq bad
  obtain ⟨_,_,_,_,_,_,_,k,l⟩ := (classification_four hK hL).mp ⟨eq,bad⟩
  exact Direct.of_product k l

theorem allDirect_five : AllDirect 5 := by
  intro K L hK hL eq bad
  obtain ⟨e,A,B,s,t,_,_,k,l|l⟩ := (classification_five hK hL).mp ⟨eq,bad⟩
  · exact Direct.of_product k l
  · let r := LinearEquiv.prodComm ℝ (ℝ × ℝ) ((ℝ × ℝ) × ℝ)
    apply Direct.of_product (e := e.trans r) (C := B) (D := A) (s := r s) (t := r t)
    · rw [← flip_product,← k,image_image]
      simp [r]
    · rw [← flip_product,← l,image_image]
      simp [r]

variable {n : ℕ} {K L : Set (EuclideanSpace ℝ (Fin n))}

/-- The rank obstruction applies to the actual summands of any chosen
factorization, so one need not make a second existential choice. -/
theorem AmbiguousSplit.overlap_dim {A B : Set (EuclideanSpace ℝ (Fin n))}
    (h : AmbiguousSplit K L A B) (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L)
    (failure : ¬ ProductPair K L) (lower : ∀ m, 4 ≤ m → m < n → AllDirect m) :
    2 ≤ finrank ℝ (directions A ⊓ directions B : Submodule ℝ _) := by
  by_contra! small
  apply failure
  suffices d : Direct K L from d.productPair hK bad
  rcases Nat.eq_zero_or_pos (finrank ℝ (directions A ⊓ directions B : Submodule ℝ _)) with z | pos
  · exact Direct.of_disjoint hK h.sum h.diff (disjoint_iff.mpr (Submodule.finrank_eq_zero.mp z))
  · have p := h.rankP
    have q := h.rankQ
    have sum := h.rank
    rw [finrank_euclideanSpace_fin] at p q sum
    exact h.shared_line hK hL eq (by omega) (lower _ (by omega) (by omega))
      (lower _ (by omega) (by omega))

/-- For a first failure of directness, the summands meet in at least
two dimensions. The two planar bases in dimension six are asymmetric. -/
theorem first_obstruction (hn : 2 ≤ n) (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L)
    (failure : ¬ ProductPair K L) (lower : ∀ m, 4 ≤ m → m < n → AllDirect m) :
    ∃ P Q, AmbiguousSplit K L P Q ∧
      2 ≤ finrank ℝ (directions P ⊓ directions Q : Submodule ℝ _) ∧
      ¬ HasCentre ((directions Q).mkQ '' K) ∧ ¬ HasCentre ((directions P).mkQ '' K) := by
  obtain ⟨A,B,h,a,b⟩ := ranked_split_bases hn hK hL eq bad
  refine ⟨A,B,h,?_,a,b⟩
  exact h.overlap_dim hK hL eq bad failure lower

local notation "E₆" => EuclideanSpace ℝ (Fin 6)

/-- The only rank configuration left by the two lower-dimensional
classifications. This predicate does not assert that a failure exists. -/
def PlaneOverlap (K L A B : Set E₆) : Prop :=
  AmbiguousSplit K L A B ∧ finrank ℝ (directions A) = 4 ∧ finrank ℝ (directions B) = 4 ∧
  finrank ℝ (directions A ⊓ directions B : Submodule ℝ E₆) = 2 ∧
  ¬ HasCentre ((directions B).mkQ '' K) ∧ ¬ HasCentre ((directions A).mkQ '' K) ∧
  ¬ FixedSections A (directions B) ∧ ¬ FixedSections B (directions A) ∧
  ¬ SectionVolumeTest A (directions B) ∧ ¬ SectionVolumeTest B (directions A)

/-- The rank obstruction applies to the prescribed pair of rates.
This lets subsequent arguments keep their original factors and charts. -/
theorem Surface.SelectedRates.plane {K L : Set E₆} {hK : Body K} {hL : Body L}
    {r s : C(E₆,ℝ)} (chosen : Surface.SelectedRates hK hL r s)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L)
    (failure : ¬ ProductPair K L) : PlaneOverlap K L (summand r) (summand s) := by
  have lower (m : ℕ) (lo : 4 ≤ m) (hi : m < 6) : AllDirect m := by
    interval_cases m
    · exact allDirect_four
    · exact allDirect_five
  obtain ⟨U,T,c,sm,df,l,rt⟩ := chosen.rates.split
    (Surface.evenTests_of_covariogram hK hL eq) chosen.left chosen.right
    (Surface.strictTests (by decide) hK hL (by simpa using congrFun eq 0) bad)
  obtain ⟨h,a,b⟩ := ranked_of_contacts hK bad c sm df l rt
  have d := h.overlap_dim hK hL eq bad failure lower
  let A := summand r
  let B := summand s
  have p := h.rankP
  have q := h.rankQ
  have sum := h.rank
  rw [finrank_euclideanSpace_fin] at p q sum
  have ca (f : FixedSections A (directions B)) :=
    failure ((Direct.of_fixedSections hK h.sum h.diff h.left.2.1 f).productPair hK bad)
  have cb (f : FixedSections B (directions A)) :=
    failure ((Direct.of_fixedSections_right hK h.sum h.diff h.right.2.1 f).productPair hK bad)
  exact ⟨h,by omega,by omega,by omega,a,b,ca,cb,
    fun f => ca (f.fixed h.left.1 h.left.2.1),fun f => cb (f.fixed h.right.1 h.right.2.1)⟩

/-- Preserve the common subsequence and both Fourier factors while
passing to the geometric rank obstruction. -/
theorem selected_six {K L : Set E₆} (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L)
    (failure : ¬ ProductPair K L) :
    ∃ a b : C(E₆,ℝ), Surface.SelectedRates hK hL a b ∧
      PlaneOverlap K L (summand a) (summand b) := by
  obtain ⟨r,s,chosen⟩ := Surface.selected_rates (by decide) hK hL eq
  exact ⟨r,s,chosen,chosen.plane eq bad failure⟩

theorem six_frontier {K L : Set E₆} (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L)
    (failure : ¬ ProductPair K L) : ∃ A B, PlaneOverlap K L A B := by
  obtain ⟨a,b,_,h⟩ := selected_six hK hL eq bad failure
  exact ⟨_,_,h⟩

/-- Precisely the outstanding implication. The converse, from a product
display to ambiguity, holds in every dimension. -/
theorem classification_six_iff :
    (∀ K L : Set E₆, Body K → Body L →
      ((covariogram K = covariogram L ∧ ¬ Equivalent K L) ↔ ProductPair K L)) ↔
    (∀ K L A B : Set E₆, Body K → Body L → covariogram K = covariogram L →
      ¬ Equivalent K L → PlaneOverlap K L A B → ProductPair K L) := by
  constructor
  · exact fun h K L _ _ hK hL eq bad _ => (h K L hK hL).mp ⟨eq,bad⟩
  · intro h K L hK hL
    refine ⟨?_,ProductPair.ambiguity⟩
    rintro ⟨eq,bad⟩
    by_contra failure
    obtain ⟨A,B,overlap⟩ := six_frontier hK hL eq bad failure
    exact failure (h K L A B hK hL eq bad overlap)

end Matheron
