import LowDimension
import SupportFaces
import ClassificationFour
import SummandRank
import SixFrontier
import PlaneTransforms
import BoundaryTest
import ModeProduct
import SquareModes
import RemainingSix
import SlopePolynomial
import AngularCover
import AngularCells
import TiltExcess
import CommonFrequency
import AngularAnchor
import ChordDensity
import ContactScales
import MeanLaw
import WallTest
import HomotheticSections
import TransportObstruction
import HorizontalSeparation
import HorizontalLens
import HorizontalModels
import LensPolygon
import LensKernel
import LensStrip
import FiveAreas
import DifferenceStability
import GraphModuli
import SliceFirst
import SlicePlane
import SliceQuadratic
import SliceRank
import SliceSummand
import SliceSegment
import EdgePolynomial
import ChordJump
import EdgePole
import ChordMass
import ChordVolume
import ChordZero
import EdgeQuadratic
import HexagonBound
import ExpSlopes
import KnotTrace
import ChordPlateau
import CornerSigns
import CornerBranches
import CornerMixed
import ArcPair
import RootSector
import CosineEscape
import EndWeights
import ContactGrid
import ContactZeros
import ContactPhase
import ContactHarmonics
import TangentProfiles
import TruncatedKernel
import BlockCost
import VerifyAxioms

open MeasureTheory Set Metric Matheron

-- Keep the main statements independent of the internal reduction interfaces.
section
variable {n : ℕ} {K L : Set (EuclideanSpace ℝ (Fin n))}

example (hn : 2 ≤ n) (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (bound : diam K ≤ 2 * Real.sqrt 2 * inradius K) : Equivalent K L :=
  Surface.uniqueness hn hK hL eq bound

example (hn : 4 ≤ n) :
    IsGLB (ambiguityRatios (EuclideanSpace ℝ (Fin n))) (2 * Real.sqrt 2) ∧
    2 * Real.sqrt 2 ∉ ambiguityRatios (EuclideanSpace ℝ (Fin n)) := sharp_infimum hn

example (P Q : Set (EuclideanSpace ℝ (Fin 3))) (hP : Body P) (hQ : Body Q)
    (eq : covariogram P = covariogram Q) : Equivalent P Q := uniqueness_three hP hQ eq

example (hn : 2 ≤ n) : (∃ P : Set (EuclideanSpace ℝ (Fin n)), Ambiguous P) ↔ 4 ≤ n :=
  ambiguity_iff_four_le hn

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "Plane" => ℝ × ℝ

open scoped Pointwise in
example {P Q : Set E₄} (hP : Body P) (hQ : Body Q) :
    (covariogram P = covariogram Q ∧ ¬ Equivalent P Q) ↔
      ∃ (e : E₄ ≃ₗ[ℝ] (Plane × Plane)) (A B : Set Plane) (s t : Plane × Plane),
        AsymmetricBody A ∧ AsymmetricBody B ∧
        (fun x => e x - s) '' P = A ×ˢ B ∧ (fun x => e x - t) '' Q = A ×ˢ (-B) :=
  classification_four hP hQ

open scoped Pointwise in
example {P : Set E₄} (hP : Body P) :
    Ambiguous P ↔ ∃ (e : E₄ ≃ₗ[ℝ] (Plane × Plane)) (A B : Set Plane) (s : Plane × Plane),
      AsymmetricBody A ∧ AsymmetricBody B ∧ (fun x => e x - s) '' P = A ×ˢ B :=
  ambiguous_four_iff hP

local notation "E₅" => EuclideanSpace ℝ (Fin 5)
local notation "Solid" => Plane × ℝ

open scoped Pointwise in
example {P Q : Set E₅} (hP : Body P) (hQ : Body Q) :
    (covariogram P = covariogram Q ∧ ¬ Equivalent P Q) ↔
      ∃ (e : E₅ ≃ₗ[ℝ] (Plane × Solid)) (A : Set Plane) (B : Set Solid) (s t : Plane × Solid),
        AsymmetricBody A ∧ AsymmetricBody B ∧ (fun x => e x - s) '' P = A ×ˢ B ∧
        ((fun x => e x - t) '' Q = A ×ˢ (-B) ∨ (fun x => e x - t) '' Q = (-A) ×ˢ B) :=
  classification_five hP hQ

open scoped Pointwise in
example {P : Set E₅} (hP : Body P) :
    Ambiguous P ↔ ∃ (e : E₅ ≃ₗ[ℝ] (Plane × Solid)) (A : Set Plane) (B : Set Solid)
      (s : Plane × Solid), AsymmetricBody A ∧ AsymmetricBody B ∧
      (fun x => e x - s) '' P = A ×ˢ B :=
  ambiguous_five_iff hP

example (hn : 2 ≤ n) (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L) :
    ∃ P Q, AmbiguousSplit K L P Q := ranked_split hn hK hL eq bad

local notation "E₆" => EuclideanSpace ℝ (Fin 6)

example {A B : Set E₆} (a : Body A) (b : Body B) (eq : covariogram A = covariogram B)
    (bad : ¬ Equivalent A B) (failure : ¬ ProductPair A B) :
    ∃ P Q, AmbiguousSplit A B P Q ∧ Module.finrank ℝ (directions P) = 4 ∧
      Module.finrank ℝ (directions Q) = 4 ∧
      Module.finrank ℝ (directions P ⊓ directions Q : Submodule ℝ E₆) = 2 ∧
      ¬ HasCentre ((directions Q).mkQ '' A) ∧ ¬ HasCentre ((directions P).mkQ '' A) ∧
      ¬ FixedSections P (directions Q) ∧ ¬ FixedSections Q (directions P) ∧
      ¬ SectionVolumeTest P (directions Q) ∧ ¬ SectionVolumeTest Q (directions P) :=
  six_frontier a b eq bad failure

example :
    (∀ A B : Set E₆, Body A → Body B →
      ((covariogram A = covariogram B ∧ ¬ Equivalent A B) ↔ ProductPair A B)) ↔
    (∀ A B P Q : Set E₆, Body A → Body B → covariogram A = covariogram B →
      ¬ Equivalent A B → PlaneOverlap A B P Q → ProductPair A B) :=
  classification_six_iff

example {A B : Set (Plane × ℝ)} (a : Fibre.Source A) (b : Fibre.Source B)
    {t : ℂ} (ht : t ≠ 0)
    (h : Filter.Eventually (fun z => Fibre.Modes.Expansion A B z) (nhds t)) :
    Fibre.Prism A ∨ Fibre.Prism B := Fibre.Modes.prism_alternative a b ht h

example {A B P Q : Set E₆} (a : Body A)
    (bad : ¬ Equivalent A B) (h : AmbiguousSplit A B P Q)
    (test : SectionVolumeTest P (directions Q)) : ProductPair A B := by
  have f := test.fixed h.left.1 h.left.2.1
  exact (Direct.of_fixedSections a h.sum h.diff h.left.2.1 f).productPair a bad

local notation "W" => (Plane × Plane) × Plane

example {K L : Set E₆} {A B : Set (Plane × ℝ)} (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (a : Fibre.Source A) (b : Fibre.Source B)
    (e : E₆ ≃ₗ[ℝ] W) (s t : W) {z : ℂ} (nz : z ≠ 0)
    (h : Filter.Eventually (fun u => Fibre.Modes.Formulas
      ((fun x => e x - s) '' K) ((fun x => e x - t) '' L) A B u) (nhds z)) :
    Fibre.Prism A ∨ Fibre.Prism B :=
  Fibre.Modes.prism_of_covariogram hK hL eq a b e s t nz h

open scoped Pointwise

example {A B : Set E₆} (a : Body A) (b : Body B) (eq : covariogram A = covariogram B)
    (bad : ¬ Equivalent A B) : ProductPair A B ↔ Splits (A-A) :=
  productPair_iff_splits a b eq bad

example :
    (∀ A B : Set E₆, Body A → Body B →
      ((covariogram A = covariogram B ∧ ¬ Equivalent A B) ↔ ProductPair A B)) ↔
    (∀ A : Set E₆, Ambiguous A → Splits (A-A)) :=
  classification_six_iff_difference

example {A B P Q : Set E₆} (a : Body A) (b : Body B) (eq : covariogram A = covariogram B)
    (bad : ¬ Equivalent A B) (sum : A = P+Q) (k : IsCompact P) (v : Convex ℝ P)
    (rank : Module.finrank ℝ (directions Q) = 4) (f : UniformVolume P (directions Q)) :
    ProductPair A B := productPair_of_uniform a b eq bad sum k v rank f

example {C : Set Plane} (k : IsCompact C) (v : Convex ℝ C)
    {t : ℂ} (ht : t ≠ 0) (nz : Complex.exp t ≠ Complex.exp (-t)) :
    ∃ a b c : ℂ, ∀ r : ℝ, 0 ≤ r →
      t^2 * Fibre.Square.diag (C + (Icc (-r) r ×ˢ Icc (-r) r)) t =
        a * Complex.exp (2*t*r) + b + c * Complex.exp (-(2*t*r)) :=
  Fibre.Square.three_terms k v ht nz

example {A B : Set E₆} (a : Body A) (b : Body B) (eq : covariogram A = covariogram B)
    (bad : ¬ Equivalent A B) (fail : ¬ ProductPair A B) :
    ∃ P Q, RemainingOverlap A B P Q :=
  remaining_six a b eq bad fail

example {C : Set Plane} (k : IsCompact C) (v : Convex ℝ C) (n : C.Nonempty) :
    Fibre.Square.numerators C 0 = (4,-8,4) :=
  Fibre.Square.at_zero k v n

example {K L P Q : Set E₆} (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L)
    (sum : K = P+Q) (k : IsCompact P) (v : Convex ℝ P) (dq : Module.finrank ℝ (directions Q) = 4)
    {a b c : E₆} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (hull : Boundary.TriangleHull P (directions Q) a b c)
    {T : Set ↥(directions P ⊓ directions Q : Submodule ℝ E₆)}
    (kt : IsCompact T) (vt : Convex ℝ T) (nt : T.Nonempty)
    (pos : 0 < Boundary.area P T a) (ab : Boundary.area P T b = Boundary.area P T a) (ac : Boundary.area P T c = Boundary.area P T a)
    (mb : Boundary.area P T ((1/2:ℝ) • a + (1/2:ℝ) • b) ≤ Boundary.area P T a)
    (mc : Boundary.area P T ((1/2:ℝ) • a + (1/2:ℝ) • c) ≤ Boundary.area P T a) : ProductPair K L :=
  Boundary.product_of_five_areas hK hL eq bad sum k v dq ha hb hc hull kt vt nt pos ab ac mb mc

open Fibre.Modes

example {K L P Q : Set E₆} {p q z : E₆ →ₗ[ℝ] Plane}
    (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (bad : ¬ Equivalent K L) (a : AmbiguousSplit K L P Q)
    (dp : Module.finrank ℝ (directions P) = 4) (dq : Module.finrank ℝ (directions Q) = 4)
    (ap : ¬ HasCentre ((directions Q).mkQ '' K))
    (aq : ¬ HasCentre ((directions P).mkQ '' K))
    (kp : LinearMap.ker p = directions Q) (kq : LinearMap.ker q = directions P)
    (iz : Function.Injective (z.comp (directions P ⊓ directions Q : Submodule ℝ E₆).subtype))
    {r s : Base → ℝ}
    (F : ∀ x ∈ p '' P, 0 ≤ r x ∧ ∃ c : Base, planeSection P p z x = {c} + box (r x))
    (G : ∀ x ∈ q '' Q, 0 ≤ s x ∧ ∃ c : Base, planeSection Q q z x = {c} + box (s x)) :
    ((∀ x ∈ p '' P, ∀ y ∈ p '' P, r x = r y) ∨
      (∀ x ∈ q '' Q, ∀ y ∈ q '' Q, s x = s y)) ∧ ProductPair K L :=
  productPair_of_parallelograms hK hL eq bad a dp dq ap aq kp kq iz F G

-- Both conclusions of the mean-fibre lemma, for a selected split.
example {K L : Set E₆} (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L) :
    ∃ P Q, AmbiguousSplit K L P Q ∧
      ¬ HasCentre ((directions Q).mkQ '' K) ∧ ¬ HasCentre ((directions P).mkQ '' K) ∧
      Mean.Balanced K P Q ∧ Mean.Balanced L P Q ∧
      ∀ c : Mean.Frame P Q, ∃ A B : Mean.Sheets,
        A.panel = c.flat '' P ∧ B.panel = c.swap.flat '' Q ∧
        HasCentre (A.mean : Set Mean.Plane) ∧ HasCentre (B.mean : Set Mean.Plane) ∧
        Mean.OddOnWall (Mean.grow A.panel (B.mean : Set Mean.Plane)) ∧
        Mean.OddOnWall (Mean.grow B.panel (A.mean : Set Mean.Plane)) :=
  Mean.selected_means hK hL eq bad

example {K L P Q : Set E₆} {p q z : E₆ →ₗ[ℝ] Base} {M N : Set Base} {r s : Base → ℝ}
    (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L)
    (a : AmbiguousSplit K L P Q)
    (dp : Module.finrank ℝ (directions P) = 4) (dq : Module.finrank ℝ (directions Q) = 4)
    (ap : ¬ HasCentre ((directions Q).mkQ '' K)) (aq : ¬ HasCentre ((directions P).mkQ '' K))
    (k : Mean.Balanced K P Q) (l : Mean.Balanced L P Q)
    (kp : LinearMap.ker p = directions Q) (kq : LinearMap.ker q = directions P)
    (iz : Function.Injective (z.comp (directions P ⊓ directions Q : Submodule ℝ E₆).subtype))
    (km : IsCompact M) (vm : Convex ℝ M) (nm : M.Nonempty)
    (kn : IsCompact N) (vn : Convex ℝ N) (nn : N.Nonempty)
    (F : ∀ x ∈ p '' P, 0 ≤ r x ∧ ∃ d : Base, planeSection P p z x = {d} + (M + box (r x)))
    (G : ∀ y ∈ q '' Q, 0 ≤ s y ∧ ∃ d : Base, planeSection Q q z y = {d} + (N + box (s y))) :
    HasCentre M ∧ HasCentre N ∧
      ((∀ x ∈ p '' P, ∀ y ∈ p '' P, r x = r y) ∨
       (∀ x ∈ q '' Q, ∀ y ∈ q '' Q, s x = s y)) ∧ ProductPair K L :=
  Mean.product_of_thick hK hL eq bad a dp dq ap aq k l kp kq iz
    (M := M) (N := N) (r := r) (s := s) ⟨km,vm,nm,F⟩ ⟨kn,vn,nn,G⟩

-- Proposition 11 with the actual arc-length and signed tests.
open Wall in
example {K L P Q : Set E₆} (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L)
    (s : PlaneOverlap K L P Q) (k : Mean.Balanced K P Q) (l : Mean.Balanced L P Q)
    (c : Mean.Frame P Q) {A B : Mean.Sheets}
    (u : A.panel = c.flat '' P) (v : B.panel = c.swap.flat '' Q)
    (b : Base ≃ₗ[ℝ] Mean.Plane)
    (test : (∃ a : ℝ, BoundaryValue (coordinates b '' enlarged c B.mean) a) ∨
      (∃ (q : Body (base (coordinates b '' enlarged c B.mean))) (D : Surface.BoundaryFrame q),
        boundaryIntegral D (sInf (fibre (coordinates b '' enlarged c B.mean) ''
          base (coordinates b '' enlarged c B.mean))) ≤ 0)) :
    ProductPair K L :=
  boundary_pair hK hL eq bad s k l c u v b (.inl test)

open Wall in
example {K L : Set E₆} (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L) (fail : ¬ ProductPair K L) :
    ∃ P Q, PlaneOverlap K L P Q ∧ Nonempty (Mean.Frame P Q) ∧
      ∀ c : Mean.Frame P Q, ∃ A B : Mean.Sheets, A.panel = c.flat '' P ∧ B.panel = c.swap.flat '' Q ∧
        ∀ b : Base ≃ₗ[ℝ] Mean.Plane, Obstruction (coordinates b '' enlarged c B.mean) ∧
          Obstruction (coordinates b '' enlarged c.swap A.mean) :=
  boundary_frontier hK hL eq bad fail

example {K L P Q : Set E₆} {p q z : E₆ →ₗ[ℝ] Base}
    (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (bad : ¬ Equivalent K L) (a : AmbiguousSplit K L P Q)
    (dp : Module.finrank ℝ (directions P) = 4) (dq : Module.finrank ℝ (directions Q) = 4)
    (ap : ¬ HasCentre ((directions Q).mkQ '' K)) (aq : ¬ HasCentre ((directions P).mkQ '' K))
    (kp : LinearMap.ker p = directions Q) (kq : LinearMap.ker q = directions P)
    (iz : Function.Injective (z.comp (directions P ⊓ directions Q : Submodule ℝ E₆).subtype))
    {l : Base →ₗ[ℝ] ℝ} (hl : l ≠ 0) {r s : Base → ℝ}
    (H : HomotheticSections P p z l r) (J : HomotheticSections Q q z l s) :
    ((∀ x ∈ p '' P, ∀ y ∈ p '' P, r x = r y) ∨
      (∀ x ∈ q '' Q, ∀ y ∈ q '' Q, s x = s y)) ∧ ProductPair K L :=
  productPair_of_homothetic_sections hK hL eq bad a dp dq ap aq kp kq iz hl H J

end

section
open Matheron.Transport
variable {K L A B : Set (EuclideanSpace ℝ (Fin 6))} {l : (EuclideanSpace ℝ (Fin 6)) →ₗ[ℝ] V} {D E : Set V} {r s : V → ℝ}
    {U : Type} [TopologicalSpace U] [InvolutiveNeg U] [ContinuousNeg U] [CompactSpace U]
    [T2Space U] [PreconnectedSpace U] [Nonempty U] {p q : U → V → Form}

example (hK : Body K) (plane : PlaneOverlap K L A B)
    (ker : LinearMap.ker l = directions B) (sur : Function.Surjective l)
    (base : closure D = l '' A)
    (C : Cap D r) (P : Charts D p) (a : ContinuousOn r (closure D))
    (split : ∀ u x, x ∈ D → p u x + p (-u) x = C.g x + C.g x)
    (op : IsOpen E) (b : ContinuousOn s E) (varies : ∃ y ∈ E, ∃ z ∈ E, s y ≠ s z)
    (cq : ∀ u, ContinuousOn (q u) (closure E)) (iq : ∀ u, InjOn (q u) (closure E)) :
    ∃ u W Z, IsCompact W ∧ IsCompact Z ∧
      diskArea D E r s (-(p u)) (q u) W Z ≠ diskArea D E r s (p (-u)) (q u) W Z :=
  disk_obstruction hK plane ker sur base C P a split op b varies cq iq

example (hK : Body K) (plane : PlaneOverlap K L A B)
    (ker : LinearMap.ker l = directions B) (sur : Function.Surjective l)
    (base : closure D = l '' A)
    (C : Cap D r) (P : Charts D p) (a : ContinuousOn r (closure D))
    (split : ∀ u x, x ∈ D → p u x + p (-u) x = C.g x + C.g x)
    (e : IsCompact (closure E)) (b : ContinuousOn s (closure E))
    (cq : ∀ u, ContinuousOn (q u) (closure E))
    (law : ∀ u W Z, IsCompact W → IsCompact Z →
      diskArea D E r s (-(p u)) (q u) W Z = diskArea D E r s (p (-u)) (q u) W Z) :
    ∃ u, ¬ DistinctMeans E s (q u) :=
  collapsed_means hK plane ker sur base C P a split e b cq law

end

section
open Fibre.Modes Fibre.Modes.Horizontal
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {K L P Q : Set E₆} {p q z : E₆ →ₗ[ℝ] Base} {C F : Set Base}
    {r s : Base → ℝ}

example
    (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (bad : ¬ Equivalent K L) (a : AmbiguousSplit K L P Q)
    (ap : ¬ HasCentre ((directions Q).mkQ '' K)) (aq : ¬ HasCentre ((directions P).mkQ '' K))
    (kp : LinearMap.ker p = directions Q) (kq : LinearMap.ker q = directions P)
    (iz : Function.Injective (z.comp (directions P ⊓ directions Q : Submodule ℝ E₆).subtype))
    (c : Template C) (d : Template F) (H : Sections P p z C r) (J : Sections Q q z F s)
    (cr : ContinuousOn r (p '' P)) (cs : ContinuousOn s (q '' Q)) :
    (((∀ x ∈ p '' P, ∀ y ∈ p '' P, r x = r y) ∨
      (∀ x ∈ q '' Q, ∀ y ∈ q '' Q, s x = s y)) ∧ ProductPair K L) ∨
      PlanarCase (p '' P) r ∨ PlanarCase (q '' Q) s :=
  planar_alternative hK hL eq bad a ap aq kp kq iz c d H J cr cs

example
    (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (bad : ¬ Equivalent K L) (a : AmbiguousSplit K L P Q)
    (ap : ¬ HasCentre ((directions Q).mkQ '' K)) (aq : ¬ HasCentre ((directions P).mkQ '' K))
    (kp : LinearMap.ker p = directions Q) (kq : LinearMap.ker q = directions P)
    (iz : Function.Injective (z.comp (directions P ⊓ directions Q : Submodule ℝ E₆).subtype))
    (c : Template C) (d : Template F) (H : Sections P p z C r) (J : Sections Q q z F s)
    (l m : Base →L[ℝ] ℝ) (u v : ℝ)
    (er : ∀ x ∈ p '' P, r x = l x + u) (es : ∀ y ∈ q '' Q, s y = m y + v) :
    ((∀ x ∈ p '' P, ∀ y ∈ p '' P, r x = r y) ∨
      (∀ x ∈ q '' Q, ∀ y ∈ q '' Q, s x = s y)) ∧ ProductPair K L :=
  product_of_affine_scales hK hL eq bad a ap aq kp kq iz c d H J l m u v er es

example {D : Set Base} (h : PlanarCase D r) (j : ℕ) (hj : j ∈ ({1,2} : Set ℕ))
    (l : Base →L[ℝ] ℝ) :
    (∫ x in D, l x * r x ^ j) * volume.real D =
      (∫ x in D, r x ^ j) * ∫ x in D, l x :=
  h.parity.barycentres h.compact h.continuous j hj l

example {D : Set Base} (h : PlanarCase D r) (j : ℕ) (hj : j ∈ ({1,2} : Set ℕ))
    (v : Base) :
    (∫ x in D ∩ {y : Base | y-v ∈ D}, r x ^ j) =
      ∫ x in D ∩ {y : Base | y-v ∈ D}, r (x-v) ^ j :=
  h.parity.intersection h.compact h.concave.1 h.continuous j hj v

example (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (bad : ¬ Equivalent K L) (fail : ¬ ProductPair K L) :
    ∃ P Q, PlaneOverlap K L P Q ∧ Nonempty (Mean.Frame P Q) ∧
      ∀ p q z : E₆ →ₗ[ℝ] Base, LinearMap.ker p = directions Q → LinearMap.ker q = directions P →
        Function.Injective (z.comp (directions P ⊓ directions Q : Submodule ℝ E₆).subtype) →
        ∀ C F r s, Model C → Model F → Sections P p z C r → Sections Q q z F s →
          ContinuousOn r (p '' P) → ContinuousOn s (q '' Q) →
          HasCentre C ∧ HasCentre F ∧ (PlanarCase (p '' P) r ∨ PlanarCase (q '' Q) s) :=
  horizontal_frontier hK hL eq bad fail

open scoped Pointwise

example {D : Set Base} (k : IsCompact D) (full : (interior D).Nonempty)
    (b : ConcaveOn ℝ D r) (c : ContinuousOn r D)
    (nc : ∃ x ∈ D, ∃ y ∈ D, r x ≠ r y) (cases : GeometricProfile D r)
    (h : ∀ l : Base →L[ℝ] ℝ,
      (∫ x in D, Real.exp (l x)*r x) / (∫ x in D, Real.exp (l x)) =
      (∫ x in D, Real.exp (-l x)*r x) / (∫ x in D, Real.exp (-l x))) :
    ∃ o : Base, (∀ x, x ∈ D ↔ o+o-x ∈ D) ∧ ∀ x ∈ D, r (o+o-x) = r x := by
  have p : FirstRatio D r := fun l => by simpa [ratio] using h l
  exact p.rigidity k full b c nc cases

example {D : Set Base} (k : IsCompact D) (full : (interior D).Nonempty)
    (b : ConcaveOn ℝ D r) (c : ContinuousOn r D) (tri : Triangular D) (h : FirstRatio D r) :
    ∀ x ∈ D, ∀ y ∈ D, r x = r y :=
  h.constant_triangle k full b c tri

example {D : Set Base} (k : IsCompact D) (full : (interior D).Nonempty)
    (b : Convex ℝ D) (c : ContinuousOn r D) (h : RealParity D r) (M : ℝ) :
    deviation D r M - D = D - deviation D r M :=
  (h.twoEven k full c).deviation_sub k b full c M

example {D : Set Base} {n τ : Base →L[ℝ] ℝ} {M : ℝ} (h : FirstRatio D r)
    (k : IsCompact D) (b : ConcaveOn ℝ D r) (full : (interior D).Nonempty)
    (c : ContinuousOn r D) (nz : ∃ z ∈ D, r z ≠ M) (upper : ∀ z ∈ D, r z ≤ M)
    (axes : ∀ u v, n u = n v → τ u = τ v → u = v)
    (top : ∀ z ∈ contacts D n, r z = M) (bottom : ∀ z ∈ contacts D (-n), r z = M) :
    sSup (τ '' contacts D n) - sInf (τ '' contacts D n) =
      sSup (τ '' contacts D (-n)) - sInf (τ '' contacts D (-n)) :=
  h.maximum_faces k b full c nz upper axes top bottom

example
    (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (bad : ¬ Equivalent K L) (a : AmbiguousSplit K L P Q)
    (ap : ¬ HasCentre ((directions Q).mkQ '' K)) (aq : ¬ HasCentre ((directions P).mkQ '' K))
    (ak : Mean.Balanced K P Q) (al : Mean.Balanced L P Q)
    (kp : LinearMap.ker p = directions Q) (kq : LinearMap.ker q = directions P)
    (iz : Function.Injective (z.comp (directions P ⊓ directions Q : Submodule ℝ E₆).subtype))
    (c : Model C) (d : Model F) (H : Sections P p z C r) (J : Sections Q q z F s)
    (cr : ContinuousOn r (p '' P)) (cs : ContinuousOn s (q '' Q))
    (left : TestedProfile (p '' P) r) (right : TestedProfile (q '' Q) s) :
    ((∀ x ∈ p '' P, ∀ y ∈ p '' P, r x = r y) ∨
      (∀ x ∈ q '' Q, ∀ y ∈ q '' Q, s x = s y)) ∧ ProductPair K L :=
  product_of_tested_profiles hK hL eq bad a ap aq ak al kp kq iz c d H J cr cs left right

example {D : Set Base} (k : IsCompact D) (full : (interior D).Nonempty)
    (b : ConcaveOn ℝ D r) (c : ContinuousOn r D)
    (nc : ∃ x ∈ D, ∃ y ∈ D, r x ≠ r y)
    (poly : ∃ V : Set Base, V.Finite ∧ D = convexHull ℝ V)
    (shape : StrictConcaveOn ℝ D r ∨
      ∀ n : Base →L[ℝ] ℝ, n ≠ 0 → ∀ x ∈ contacts D n, (∃ z ∈ D, r x < r z) →
        ¬ ∃ R > 0, ∀ z ∈ ball x R ∩ D, ∀ w ∈ ball x R ∩ D, n z = n w → r z = r w)
    (h : ∀ l : Base →L[ℝ] ℝ,
      (∫ x in D, Real.exp (l x)*r x) / (∫ x in D, Real.exp (l x)) =
      (∫ x in D, Real.exp (-l x)*r x) / (∫ x in D, Real.exp (-l x))) :
    ∃ o : Base, (∀ x, x ∈ D ↔ o+o-x ∈ D) ∧ ∀ x ∈ D, r (o+o-x) = r x := by
  have p : FirstRatio D r := fun l => by simpa [ratio] using h l
  exact p.polygon k b full c nc poly shape

end

run_cmd Lean.Elab.Command.liftCoreM auditMatheron
