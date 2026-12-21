import GridSections
import GridSegments
import OneSidedMinima
import ScaledTest

/-! The contact tests can be combined with two paired minima,
or with one paired minimum and a local condition on the sizes of
homothetic sections of the other summand. -/
open Set MeasureTheory Filter Metric Matheron.Surface
open scoped Topology Pointwise
noncomputable section
namespace Matheron
open Liu Contact
local notation "X" => EuclideanSpace ℝ (Fin 6)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "V" => (X →L[ℝ] ℂ)
variable {K L : Set X} {b : C(X,ℝ)}
local notation "Frame" => (X ≃L[ℝ] (Plane × Y))

/-- Each frame is chosen independently. The common plane and a
linear retraction onto it are constructed inside the proof. -/
def Boundary.PairedMinima (P Q : Set X) : Prop :=
  ∃ (e e' : Frame) (R S : Set Y),
    (∀ z, (e z).1 = 0 ↔ z ∈ directions P) ∧ (∀ z, (e' z).1 = 0 ↔ z ∈ directions Q) ∧
    PairedMinimum (e '' Q) R ∧ PairedMinimum (e' '' P) S

/-- Both hypotheses still have to be proved for arbitrary bodies.
The geometric input now works only outside the minimum criterion. -/
theorem classification_six_of_contact_areas (hK : Body K) (hL : Body L)
    (rays : covariogram K = covariogram L → ¬ Equivalent K L →
      ∀ a b, RemainingOverlap K L (summand a) (summand b) →
        Surface.SelectedRates hK hL a b →
          DirectionTest K (-L) a ∧ DirectionTest K L b)
    (geometry : covariogram K = covariogram L → ¬ Equivalent K L →
      ∀ (a b : C(X,ℝ)) (f g : V → ℂ) (k : ℕ → ℕ),
      RemainingOverlap K L (summand a) (summand b) → Surface.SelectedRates hK hL a b →
      Factorization K L f g → StrictMono k → AxisGrowth f k a → AxisGrowth g k b →
      ExpandedAtAllCenters f a (summand b) → ExpandedAtAllCenters g b (summand a) →
      Boundary.LinesAtContacts K (summand a) (summand b) →
      Boundary.LinesAtContacts K (summand b) (summand a) →
      Boundary.CentralSections (summand a) (summand b) →
      Boundary.CentralSections (summand b) (summand a) →
      Boundary.ContactAreas K (summand a) (summand b) →
      ¬ Boundary.PairedMinima (summand a) (summand b) → Splits (K-K)) :
    (covariogram K = covariogram L ∧ ¬ Equivalent K L) ↔ SixProducts K L := by
  apply classification_six_of_central_contacts hK hL rays
  intro eq bad a b f g k rem sel fact hk af ag left right _ _ ca cb
  obtain ⟨z,hz⟩ := hK.full.mono interior_subset
  rw [rem.prior.plane.1.sum] at hz
  obtain ⟨p,hp,q,hq,_⟩ := hz
  have ef := (left p hp).1
  have eg := (right q hq).1
  obtain ⟨ab,ba⟩ := Boundary.all_lines_of_expansions hK hL rem sel fact hk af ag ef eg
  apply geometry eq bad a b f g k rem sel fact hk af ag left right ab ba ca cb
    (Boundary.areas_of_expansions hK hL rem fact ef eg)
  rintro ⟨e,e',R,S,pa,pb,ga,gb⟩
  apply rem.prior.common
  exact (sixProducts_iff_splits hK hL eq bad).mp
    (Boundary.sixProducts_of_paired_minima hK hL eq bad sel fact hk af ag ef eg
      pa pb ga gb)

/-- A common model in the intersection of the direction spaces.
The first summand has homothetic ends, the second has a paired minimum. -/
def Boundary.LocalScales (P Q : Set X) : Prop :=
  ∃ (e e' : Frame) (T : Set ↥(commonPlane Q P)),
    (∀ z, (e z).1 = 0 ↔ z ∈ directions P) ∧ (∀ z, (e' z).1 = 0 ↔ z ∈ directions Q) ∧
    PairedMinimum (e '' Q) (inFibre e T) ∧ CountableScales P e' T

/-- Only geometric data on the selected summands and the two direction
tests are required. The expansion and the choice of a common sequence
of rates are internal to the proof. -/
theorem classification_six_of_local_scales (hK : Body K) (hL : Body L)
    (test : covariogram K = covariogram L → ¬ Equivalent K L →
      ∀ a b, RemainingOverlap K L (summand a) (summand b) →
        Surface.SelectedRates hK hL a b →
          DirectionTest K (-L) a ∧ DirectionTest K L b ∧
          (Boundary.PairedMinima (summand a) (summand b) ∨
            Boundary.LocalScales (summand a) (summand b))) :
    (covariogram K = covariogram L ∧ ¬ Equivalent K L) ↔ SixProducts K L := by
  apply classification_six_of_contact_areas hK hL
  · intro eq bad a b rem sel
    obtain ⟨ta,tb,_⟩ := test eq bad a b rem sel
    exact ⟨ta,tb⟩
  intro eq bad a b f g k rem sel fact hk af ag left right _ _ _ _ _ deny
  obtain ⟨e,e',T,pa,pb,ga,gb⟩ := (test eq bad a b rem sel).2.2.resolve_left deny
  obtain ⟨z,hz⟩ := hK.full.mono interior_subset
  rw [rem.prior.plane.1.sum] at hz
  obtain ⟨p,hp,q,hq,_⟩ := hz
  exact (sixProducts_iff_splits hK hL eq bad).mp
    (Boundary.sixProducts_of_countable_scales hK hL eq bad sel fact hk af ag
      (left p hp).1 (right q hq).1 pa pb ga gb)

/-- The earlier formulation follows by forgetting the area conclusion. -/
theorem classification_six_of_remaining_sections (hK : Body K) (hL : Body L)
    (rays : covariogram K = covariogram L → ¬ Equivalent K L →
      ∀ a b, RemainingOverlap K L (summand a) (summand b) →
        Surface.SelectedRates hK hL a b →
          DirectionTest K (-L) a ∧ DirectionTest K L b)
    (geometry : covariogram K = covariogram L → ¬ Equivalent K L →
      ∀ (a b : C(X,ℝ)) (f g : V → ℂ) (k : ℕ → ℕ),
      RemainingOverlap K L (summand a) (summand b) → Surface.SelectedRates hK hL a b →
      Factorization K L f g → StrictMono k → AxisGrowth f k a → AxisGrowth g k b →
      ExpandedAtAllCenters f a (summand b) → ExpandedAtAllCenters g b (summand a) →
      Boundary.LinesAtContacts K (summand a) (summand b) →
      Boundary.LinesAtContacts K (summand b) (summand a) →
      Boundary.CentralSections (summand a) (summand b) →
      Boundary.CentralSections (summand b) (summand a) →
      ¬ Boundary.PairedMinima (summand a) (summand b) → Splits (K-K)) :
    (covariogram K = covariogram L ∧ ¬ Equivalent K L) ↔ SixProducts K L := by
  apply classification_six_of_contact_areas hK hL rays
  intro eq bad a b f g k rem sel fact hk af ag left right ab ba ca cb _
  exact geometry eq bad a b f g k rem sel fact hk af ag left right ab ba ca cb

/-- On the selected overlap a single axis on each side and paired
minima suffice. A second sufficient case needs only one exposed
point on each side, with the two normals in their quotient planes. -/
theorem classification_six_of_single_axes (hK : Body K) (hL : Body L)
    (test : covariogram K = covariogram L → ¬ Equivalent K L →
      ∀ a b, RemainingOverlap K L (summand a) (summand b) →
        Surface.SelectedRates hK hL a b →
          SingleAxis K (-L) a ∧ SingleAxis K L b ∧
          (Boundary.PairedMinima (summand a) (summand b) ∨
            Boundary.PointSupport (summand b) (summand a) ∧
            Boundary.PointSupport (summand a) (summand b))) :
    (covariogram K = covariogram L ∧ ¬ Equivalent K L) ↔ SixProducts K L := by
  apply classification_six_of_contact_areas hK hL
  · intro eq bad a b rem sel
    obtain ⟨l,r,_⟩ := test eq bad a b rem sel
    exact ⟨.inr (.inr (TangentAxis.of_single l)),.inr (.inr (TangentAxis.of_single r))⟩
  intro eq bad a b _ _ _ rem sel _ _ _ _ _ _ _ _ _ _ areas deny
  rcases (test eq bad a b rem sel).2.2 with paired | points
  · exact (deny paired).elim
  obtain ⟨split,_,_,dim,_⟩ := rem.prior.plane
  exact (areas.no_point_pair hK split.sum split.left.1 split.left.2.1
    split.right.1 split.right.2.1 dim points).elim

end Matheron
