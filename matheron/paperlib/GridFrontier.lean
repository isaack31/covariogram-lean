import IncompatibleShapes

/-! The remaining geometric problem in dimension six, with both
families chosen from the same coordinates and both signs of each
slope. The simultaneous fixed case is absent. -/

open Set Filter Matheron.Boundary Matheron.Liu Matheron.Contact Matheron.Mean
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "Z" => (E₆ →L[ℝ] ℂ)
local notation "Coords" => ((X × X) × X)
local notation "Frame" => (E₆ ≃L[ℝ] (X × EuclideanSpace ℝ (Fin 4)))

open Matheron.FourRays
variable {I J : Set (X × X)} {F : Family I} {G : Family J}

/-- All contacts in this family are regular, and no single shape
occurs at infinitely many distinct slopes. -/
structure Family.WithoutRepetition (F : Family I) : Prop where
  smooth : corners (base I) = ∅
  regular : ∀ i, regularContact (base I) (F.point i) (normal i)
  many_shapes : ¬ (range F.sets).Countable
  finite : ∀ i, (F.slope '' {k | F.sets k = F.sets i}).Finite

theorem Family.without_repetition (no : ¬ F.Repeats) : F.WithoutRepetition := by
  have empty : ¬ (corners (base I)).Nonempty := mt F.repeats_at_corner no
  refine ⟨not_nonempty_iff_eq_empty.mp empty,fun i => ?_,
    mt F.repeats_of_countable no,fun i => not_infinite.mp fun inf => no ⟨i,inf⟩⟩
  by_contra h
  exact empty ⟨_,corner_of_irregular i.2.ne (F.exposed i).1 (F.exposed i).2.1 h⟩

theorem CentredGrid.opposite_of_nonpolygonal (h : CentredGrid F G)
    (r : F.Repeats) (a : ¬ F.Fixed) (p : ¬ F.Polygonal) :
    ∀ j l, G.slope j = G.slope l → G.shape j = G.shape l := by
  intro j l eq
  by_contra ne
  exact p (h.polygonal_side r a (j := j) (l := l) (Or.inr eq) ne)

/-- On the nonrepeating side, either a nonzero shape is isolated
or one opposite shape has uncountably many incompatible partners. -/
def Family.Obstruction (F : Family I) (G : Family J) :=
  F.WithoutRepetition ∧ (F.Isolated G ∨ G.ManyFailures F)

private theorem obstruction (no : ¬ F.Repeats) (sep : ¬ F.Linked G) : F.Obstruction G := by
  have reg := Family.without_repetition no
  refine ⟨reg,?_⟩
  by_contra! h
  exact sep (Family.linked_of_few reg.many_shapes h.2 h.1).swap

/-- All four branches concern the chosen boundary sections only.
The interior sections need not be translates of these shapes. -/
def Cases (F : Family I) (G : Family J) :=
  (F.Fixed ∧ ¬ G.Fixed) ∨ (G.Fixed ∧ ¬ F.Fixed) ∨
    (¬ F.Fixed ∧ ¬ G.Fixed ∧
      ((F.Polygonal ∧ G.Polygonal) ∨
      (¬ (F.Polygonal ∧ G.Polygonal) ∧ (F.Obstruction G ∨ G.Obstruction F) ∧
        ¬ F.Linked G ∧ (F.FailedRows G ∨ G.FailedRows F))))

theorem CentredGrid.cases_of_not_both_fixed (h : CentredGrid F G)
    (no : ¬ (F.Fixed ∧ G.Fixed)) : Cases F G := by
  by_cases a : F.Fixed
  · exact Or.inl ⟨a,fun b => no ⟨a,b⟩⟩
  by_cases b : G.Fixed
  · exact Or.inr (Or.inl ⟨b,a⟩)
  refine Or.inr (Or.inr ⟨a,b,?_⟩)
  by_cases p : F.Polygonal ∧ G.Polygonal
  · exact Or.inl p
  have sep := mt (h.linked_iff_polygonal a b).mp p
  refine Or.inr ⟨p,?_,sep,h.failed_rows a b p⟩
  by_cases r : F.Repeats
  · exact Or.inr (obstruction (fun s => p (h.polygonal r s a b)) (fun l => sep l.swap))
  exact Or.inl (obstruction r sep)

variable {K L P Q : Set E₆} {p q : E₆} {f g : Z → ℂ}

def BoundaryGrid (K P Q : Set E₆) (p q : E₆) :=
  ∃ φ : E₆ ≃L[ℝ] Coords,
    (∀ z, (φ z).1.1 = 0 ↔ z ∈ directions Q) ∧ (∀ z, (φ z).1.2 = 0 ↔ z ∈ directions P) ∧
    let U := plot (rowMap φ) (fibreMap φ) P p
    let V := plot (colMap φ) (fibreMap φ) Q q
    Chart K U V φ (p+q) ∧ ∃ (F : Family U) (G : Family V), CentredGrid F G ∧ Cases F G

theorem boundary_grid (hK : Body K) (hL : Body L) (fac : Factorization K L f g)
    (split : PlaneOverlap K L P Q) (no : ¬ Splits K) (hp : p ∈ P) (hq : q ∈ Q)
    (uf : UniformExpansion (recentered f p) {i | ∀ z ∈ directions P, i z = 0})
    (ug : UniformExpansion (recentered g q) {i | ∀ z ∈ directions Q, i z = 0})
    (outside : ¬ PairedMinima P Q) : BoundaryGrid K P Q p q := by
  obtain ⟨φ,A,B,ma,mb,ka,kb,chart,F,G,h⟩ := centred_of_overlap hK hL fac split no hp hq uf ug
  refine ⟨φ,ka,kb,chart,F,G,h,h.cases_of_not_both_fixed ?_⟩
  rintro ⟨a,b⟩
  exact outside (paired_of_fixed hp hq split.1.left.1 split.1.right.1 ma mb ka kb a b)

end Matheron.DoubleTilt

namespace Matheron
open DoubleTilt
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "Z" => (E₆ →L[ℝ] ℂ)
variable {K L : Set E₆}

/-- The two unresolved inputs are explicit. The second may use the
centred grid for any two origins in the selected summands. -/
theorem classification_six_of_boundary_grid (hK : Body K) (hL : Body L)
    (rays : covariogram K = covariogram L → ¬ Equivalent K L →
      ∀ a b, RemainingOverlap K L (summand a) (summand b) →
        Surface.SelectedRates hK hL a b →
          DirectionTest K (-L) a ∧ DirectionTest K L b)
    (geometry : covariogram K = covariogram L → ¬ Equivalent K L →
      ∀ (a b : C(E₆,ℝ)) (f g : Z → ℂ) (k : ℕ → ℕ),
      RemainingOverlap K L (summand a) (summand b) → Surface.SelectedRates hK hL a b →
      Factorization K L f g → StrictMono k → AxisGrowth f k a → AxisGrowth g k b →
      ExpandedAtAllCenters f a (summand b) → ExpandedAtAllCenters g b (summand a) →
      LinesAtContacts K (summand a) (summand b) → LinesAtContacts K (summand b) (summand a) →
      CentralSections (summand a) (summand b) → CentralSections (summand b) (summand a) →
      ContactAreas K (summand a) (summand b) → ¬ PairedMinima (summand a) (summand b) →
      (∀ p ∈ summand a, ∀ q ∈ summand b, BoundaryGrid K (summand a) (summand b) p q) →
        Splits (K-K)) :
    (covariogram K = covariogram L ∧ ¬ Equivalent K L) ↔ SixProducts K L := by
  apply classification_six_of_contact_areas hK hL rays
  intro eq bad a b f g k rem sel fac hk af ag left right ab ba ca cb pos outside
  apply geometry eq bad a b f g k rem sel fac hk af ag left right ab ba ca cb pos outside
  exact fun p hp q hq => boundary_grid hK hL fac rem.prior.plane rem.prior.left hp hq
    (left p hp).1 (right q hq).1 outside

end Matheron
