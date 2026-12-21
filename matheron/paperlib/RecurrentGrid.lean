import ThinGrid
import TrackedGrid

/-! Discard the slopes of rare shapes on each side of the grid.
The condition of countability is tested on the restricted family.
The selection does not use continuity of the section in the normal. -/
open Set Filter Matheron.Contact Matheron.Boundary
open scoped Pointwise Topology
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E" => EuclideanSpace ℝ (Fin 6)
variable {I J : Set (X × X)} {F : Family I} {G : Family J}
    {K P Q : Set E} {p : E} {π σ : E →ₗ[ℝ] X}

def Family.Recurrent (F : Family I) : Prop :=
  (range F.sets).Countable → ∀ i, ¬ (F.slope '' {j | F.sets j = F.sets i}).Countable

theorem Family.Recurrent.recurs (h : F.Recurrent) (few : (range F.sets).Countable)
    (i : F.idx) : Recurs F.slope F.sets i :=
  fun fin => h few i fin.countable

theorem Tracked.keep {F : Family (plot π σ P p)} (h : Tracked K P Q π σ p F)
    {R : Set ℝ} (hr : R ∈ residual ℝ) : Tracked K P Q π σ p (DoubleTilt.keep F hr) :=
  fun i => h (⟨i.1,i.1.property.1⟩,i.2)

private theorem residual_complement {D : Set ℝ} (hd : D.Countable) :
    Dᶜ ∈ residual ℝ := by
  have off : (⋂ t ∈ D, ({t}ᶜ : Set ℝ)) ∈ residual ℝ :=
    (countable_bInter_mem hd).mpr fun t _ => residual_of_dense_open
      isOpen_compl_singleton (dense_compl_singleton _)
  exact mem_of_superset off fun t h ht => mem_iInter₂.mp h t ht rfl

/-- Only countably many slopes need to be removed after the choice of
the analytic good set. A shape seen at a surviving slope remains uncountably
frequent after deletion, even when both orientations were affected. -/
theorem select_recurrent (F : Family I) {R : Set ℝ} (hr : R ∈ residual ℝ) :
    ∃ S : Set ℝ, ∃ hs : S ∈ residual ℝ, S ⊆ R ∧ (keep F hs).Recurrent := by
  by_cases few : (range (keep F hr).sets).Countable
  case neg => exact ⟨R,hr,Subset.rfl,fun hc => (few hc).elim⟩
  let slopes (A : Set X) := F.slope '' {i | F.slope i ∈ R ∧ F.sets i = A}
  let bad := {A ∈ range (keep F hr).sets | (slopes A).Countable}
  let D := ⋃ A ∈ bad, slopes A
  have small : D.Countable :=
    (few.mono (show bad ⊆ range (keep F hr).sets from fun _ h => h.1)).biUnion fun _ h => h.2
  have hs := inter_mem hr (residual_complement small)
  refine ⟨R ∩ Dᶜ,hs,inter_subset_left,?_⟩
  intro _ i rare
  let j : F.idx := (⟨i.1,i.1.property.1⟩,i.2)
  have cut : (slopes (F.sets j)).Countable := by
    refine (small.union rare).mono ?_
    rintro _ ⟨l,⟨hl,eq⟩,rfl⟩
    by_cases h : F.slope l ∈ D
    · exact .inl h
    exact .inr ⟨(⟨l.1,⟨l.1.property,hl,h⟩⟩,l.2),eq,rfl⟩
  have hit : F.sets j ∈ range (keep F hr).sets :=
    ⟨(⟨i.1,⟨i.1.property.1,i.1.property.2.1⟩⟩,i.2),rfl⟩
  exact i.1.property.2.2 (mem_iUnion₂.mpr ⟨_,⟨hit,cut⟩,j,⟨i.1.property.2.1,rfl⟩,rfl⟩)

/-- The cross identity now holds for any pair of shapes in a countable
family, including shapes which occurred at exceptional slopes originally. -/
theorem Family.Recurrent.cross (h : F.Recurrent) (few : (range F.sets).Countable)
    (law : SlopeGerm F (sectionLaplace J)) (i k : F.idx) :
    ∀ᶠ w in 𝓝 0, sectionLaplace J (F.sets i) w * sectionLaplace J (F.sets k) (-w) =
      sectionLaplace J (F.sets i) (-w) * sectionLaplace J (F.sets k) w :=
  law.cross (h.recurs few i) (h.recurs few k)

theorem Family.Recurrent.no_extension (h : F.Recurrent) (few : (range F.sets).Countable)
    (law : SlopeGerm F (sectionLaplace J)) (cmp : SegmentComparison F J)
    (i k : F.idx) {a : X} (na : a ≠ 0) : F.sets k ≠ F.sets i + rod a :=
  fun eq => law.no_segment cmp ⟨i,k,h.recurs few i,h.recurs few k,a,na,eq⟩

end Matheron.DoubleTilt
