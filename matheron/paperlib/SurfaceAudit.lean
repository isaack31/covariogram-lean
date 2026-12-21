import ZeroContact
import SixAudit
import CoefficientLimit
import HexagonalRanks
import HexagonSector
import PhaseLength
import BoxGrid
import ContactTilts
import VertexOffsets
import CapExclusion
import RelativeChords
import RealTube
import TiltBounds
import SupportFaces
import HomotheticSections
import TransportObstruction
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
import ChordJump
import ChordZero
import EdgeQuadratic
import HexagonBound
import KnotTrace
import ChordPlateau
import CornerSigns
import CornerBranches
import CornerMixed
import ArcPair
import RootSector
import EndWeights
import ContactZeros
import ContactPhase
import TiltedWidths
import TwoDescents
import ChordComparison
import MixedCoordinates
import ScaleCurve
import AxialFactors
import SmallArea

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

-- Geometric estimate for the weighted lower graph in sheared coordinates.
open Matheron.Contact in
example {D : Set (ℝ × ℝ)} (k : IsCompact D) (cv : Convex ℝ D)
    {H h r q : ℝ} (top : (0,0) ∈ D) (ctr : (0,H) ∈ D)
    (above : ∀ p ∈ D, 0 ≤ p.2) (ph : 0 < h) (deep : 2*h ≤ H)
    (pr : 0 < r) (small : 2*r ≤ 1) (shear : 4*|q| * r ≤ 1) :
    (1/8)*min (angularGraphMass D q r) (h/r) ≤ chordWidth D h ∧
      chordWidth D h ≤ 4*(angularGraphMass D q r + h/r) :=
  chord_graph_estimate k cv top ctr above ph deep pr small shear

-- Bound on actual disk counts and exact assumptions of the dimension-six reduction.
section
open Matheron.Liu
open scoped Pointwise
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "Dual₆" => (E₆ →L[ℝ] ℂ)
variable {K L : Set E₆}

example {g : Dual₆ → ℂ} (ht : FiniteType g) (an : AnalyticOnNhd ℂ g univ)
    {v l r : Dual₆} (nv : g v ≠ 0) (patch : ClearPatch g v l r) :
    ∃ k : ℕ, ∀ z s, diskCount g v l r z s < (k:ℝ)+1 :=
  ht.uniform_on_chart an nv patch

example (hK : Body K) (hL : Body L)
    (localProof : covariogram K = covariogram L → ¬ Equivalent K L →
      ∀ (a b : C(E₆,ℝ)) (f g : Dual₆ → ℂ) (k : ℕ → ℕ),
      PlaneOverlap K L (summand a) (summand b) → Surface.SelectedRates hK hL a b →
      Factorization K L f g → StrictMono k → AxisGrowth f k a → AxisGrowth g k b →
      CenteredGrowth f k a → CenteredGrowth g k b →
      ∃ p ∈ summand a, ∃ q ∈ summand b, LocalBands (recentered f p) a ∧
        LocalBands (recentered g q) b)
    (geometry : covariogram K = covariogram L → ¬ Equivalent K L →
      ∀ (a b : C(E₆,ℝ)) (f g : Dual₆ → ℂ) (k : ℕ → ℕ),
      PlaneOverlap K L (summand a) (summand b) → Surface.SelectedRates hK hL a b →
      Factorization K L f g → StrictMono k → AxisGrowth f k a → AxisGrowth g k b →
      ∀ p ∈ summand a, ∀ q ∈ summand b, UniformExpansion (recentered f p) (horizontal a) →
        UniformExpansion (recentered g q) (horizontal b) →
        (CommonSections a (summand b) → SeparatedTop (recentered f p) (horizontal a)) →
        (CommonSections b (summand a) → SeparatedTop (recentered g q) (horizontal b)) →
        Splits (K-K)) :
    (covariogram K = covariogram L ∧ ¬ Equivalent K L) ↔ SixProducts K L :=
  classification_six_of_bands hK hL localProof geometry

end

section
open Matheron.Contact Matheron.Surface
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

example {D : Set E₂} (hD : Body D) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/4 ∧ ∀ n : E₂, ‖n‖ = 1 → ∀ h r : ℝ,
      0 < h → h ≤ δ → 0 < r → r ≤ δ → ∀ U : Set E₂, CapWindow n r U →
      (1/8)*min ((surface (body hD)).real U) (h/r) ≤ chordDiameter D n h ∧
      chordDiameter D n h ≤ 4*((surface (body hD)).real U + h/r) :=
  uniform_chords hD

example (P : CurvatureProfile) {u δ A : ℝ} {z : ℂ}
    (hu : 0 ≤ u) (su : u ≤ 1) (pd : 0 < δ) (top : P.height 1 ≤ A)
    (bend : δ ≤ P.height u - u * P.height 1) (hr : 0 ≤ z.re) (unit : ‖z‖ ≤ 1) :
    δ^2 * ‖z‖^2 ≤ 64*A*‖P.transform z‖ :=
  P.transform_bound hu su pd top bend hr unit

end

section
open Matheron.Contact Matheron.Surface
open scoped Topology
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

example (P : CurvatureProfile) [SFinite P.κ] {z : ℂ} (hr : 0 ≤ z.re) (small : ‖z‖ ≤ 1) :
    Filter.Tendsto (fun ε : ℝ => normalizedLaplace P.height (z+ε))
      (𝓝[>] 0) (𝓝 (P.transform z)) :=
  P.abel hr small

example {K : Set E₂} (hK : Body K) {B a b : ℝ} (pB : 0 < B) (pa : 0 < a) (pb : 0 < b) :
    ∃ V ≥ (2:ℝ), ∀ γ > (0:ℝ), ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ n : E₂, ‖n‖ = 1 →
      GoodScale (surface (body hK)) B V n s →
      ∀ h : ℝ, a*Real.exp (-s) ≤ h → h ≤ b*Real.exp (-s) →
      ∀ w : ℂ, γ ≤ (h*w).re → ‖h*w‖ ≤ 1 → chordIntegral K n w ≠ 0 :=
  chord_zero_free hK pB pa pb

end

section
open Matheron.Contact
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

example {L : ℝ → ℝ} {z : ℂ} (cc : ConcaveOn ℝ (Ioo 0 1) L)
    (nn : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ L t)
    (hx : 2 ≤ z.re) (log : 1 + Real.log (4*(1+‖z‖)) ≤ z.re) :
    L (1/2) ≤ z.re * (unitTransform z L).re :=
  log_region_bound cc nn ⟨hx,log⟩

example {K : Set E₂} {n : E₂} {w : ℂ} (hK : Body K) (hn : ‖n‖ = 1)
    (hz : 1 + Real.log (4*(1+normalWidth K n*‖w‖)) ≤ normalWidth K n*w.re)
    (wide : 2 ≤ normalWidth K n*w.re) : chordIntegral K n w ≠ 0 :=
  log_chord_zero_free hK hn hz wide

end

section
open Matheron.Contact
open scoped RealInnerProductSpace
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

example {L : ℝ → ℝ} {z : ℂ} (cc : ConcaveOn ℝ (Ioo 0 1) L)
    (nn : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ L t) (hz : LogRegion z) :
    3*(unitTransform z.re L).re ≤ 4*(unitTransform z L).re :=
  log_region_comparison cc nn hz

example {K : Set E₂} {n : E₂} (hK : Body K) (hn : ‖n‖ = 1) (w : ℂ) :
    chordIntegral K n w =
      decay w (supportValue K 0 n) * ∫ y in K, Complex.exp (w*⟪n,y⟫) :=
  chord_integral_plane hK hn w

example {K : Set E₂} {n : E₂} {w : ℂ} (hK : Body K) (hn : ‖n‖ = 1)
    (hz : LogRegion (normalWidth K n*w)) {q : E₂ → ℂ}
    (int : IntegrableOn (fun y => q y * planeKernel K n w y) K)
    (small : 4*‖w‖^2 * (∫ y in K, ‖q y-1‖ * ‖planeKernel K n w y‖) <
      3*w.re^2 * (∫ y in K, ‖planeKernel K n w y‖)) :
    (∫ y in K, q y * planeKernel K n w y) ≠ 0 :=
  weighted_chord_zero_free hK hn hz int small

end

section
open Matheron.Contact
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

example {L : ℝ → ℝ} {z : ℂ} (cc : ConcaveOn ℝ (Ioo 0 1) L)
    (nn : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ L t) (px : 0 < z.re) :
    (1 - |z.im|/(Real.exp z.re-1-z.re)) * (unitTransform z.re L).re ≤
      (unitTransform z L).re :=
  relative_transform cc nn px

example {K : Set E₂} {n : E₂} {w : ℂ} (hK : Body K) (hn : ‖n‖ = 1)
    (px : 0 < w.re) (gap : 1+normalWidth K n*w.re+normalWidth K n*|w.im| <
      Real.exp (normalWidth K n*w.re)) : chordIntegral K n w ≠ 0 :=
  chord_zero_free_exp hK hn px gap

example {K : Set E₂} {n : E₂} {w : ℂ} (hK : Body K) (hn : ‖n‖ = 1)
    (px : 0 < w.re) {q : E₂ → ℂ}
    (int : IntegrableOn (fun y => q y * planeKernel K n w y) K)
    (small : ‖w‖^2 * (∫ y in K, ‖q y-1‖ * ‖planeKernel K n w y‖) <
      chordRatio (normalWidth K n*w) * w.re^2 * (∫ y in K, ‖planeKernel K n w y‖)) :
    (∫ y in K, q y * planeKernel K n w y) ≠ 0 :=
  weighted_chord_comparison hK hn px int small

end

section
open Matheron.Contact Filter
open scoped Topology
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

example {J : Set ℝ} {φ : ℝ → ℝ} {a b t : ℝ} (m : MeasurableSet J)
    (bd : Bornology.IsBounded J) (pos : 0 < volume.real J) (hφ : Measurable φ)
    (ha : 0 < a) (hb : 0 < b)
    (eq : ∀ᶠ u in 𝓝 t, ‖profileWave J φ a u‖ = ‖profileWave J φ b u‖) : a = b :=
  local_scale_unique m bd pos hφ ha hb eq

example {K L : Set E₆} {P Q R S : Set E₄}
    {ρ : ℂ} {N : NormalSweep K E₄ ρ} {F : CapFrame E₆}
    {f g : (E₆ →L[ℝ] ℂ) → ℂ}
    (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (fact : Matheron.Liu.Factorization K L f g) (hP : Body P) (hQ : Body Q) (hS : Body S)
    {J : Set ℝ} {φ : ℝ → ℝ} (h : BoundedPhase J φ) {a r : ℝ}
    (ha : 0 < a) (small : a < 1) (hr : 0 < r)
    (vertical : ∀ᶠ ξ in 𝓝 (0:E₄), VerticalLimits F N L P Q R S
      (profileWave J φ 1 0) (profileWave J φ a 0) ξ)
    (samples : ∀ᶠ ξ in 𝓝 (0:E₄), sampleRows N L P Q R S
      (profileWave J φ 1 0) (profileWave J φ a 0) ξ)
    (tangent : TangentLimits F N L P Q R S (profileWave J φ 1) (profileWave J φ a) r) :
    ∀ᶠ j in atTop, g (F.seed j) ≠ 0 :=
  bounded_cap_exclusion hK hL eq fact hP hQ hS h ha small hr vertical samples tangent

example {ψ : ℝ → ℝ} (s t : Jumps.Half ψ) (m : Measurable ψ)
    (h : Tendsto (fun n => ‖s.cut 1 0 n + t.cut 1 0 n‖) atTop (𝓝 0)) :
    (∀ n, s.sine n = 0 ∧ t.sine n = 0) ∧ s.D 0 = 0 ∧ t.D 0 = 0 :=
  s.vanishing t m h

example {J : Set ℝ} {φ : ℝ → ℝ} {a : ℝ} (p : ClosedPhase J φ) (ha : 0 < a) :
    ∃! A, ImproperProfile J φ a A := p.existsUnique_profile ha

example {J : Set ℝ} {φ : ℝ → ℝ} {a c : ℝ} {A B : ℝ → ℂ}
    (nt : J.Nontrivial) (m : Measurable φ) (cv : ConvexOn ℝ J φ)
    (cl : ∀ r : ℝ, IsClosed {u | u ∈ J ∧ φ u ≤ r})
    (bound : ∃ (k γ C : ℝ), 0 < k ∧ 0 < γ ∧ ∀ x ∈ J, k * |x| ^ (1+γ) - C ≤ φ x)
    (ha : 0 < a) (hlt : a < 1)
    (f : ImproperProfile J φ 1 A) (g : ImproperProfile J φ a B)
    (hA : A c ≠ 0) (hB : B c ≠ 0) :
    ∃ t ∈ connectedComponentIn {x | A x ≠ 0 ∧ B x ≠ 0} c, ‖A t‖ ≠ ‖B t‖ :=
  ClosedPhase.oscillation ⟨nt,m,cv,cl,bound⟩ ha hlt f g hA hB

example {K L : Set E₆} {P Q R S : Set E₄}
    {ρ : ℂ} {N : NormalSweep K E₄ ρ} {F : CapFrame E₆}
    {f g : (E₆ →L[ℝ] ℂ) → ℂ}
    (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (fact : Matheron.Liu.Factorization K L f g) (hP : Body P) (hQ : Body Q) (hS : Body S)
    (d : ChordSides) {C u : ℝ} (pc : 0 < C)
    (env : ∀ s > 0, d.left s + d.right s ≤ chordEnvelope C s)
    (hu : u ∈ Ioc (0:ℝ) 1) (bend : u*(d.left 1+d.right 1) < d.left u+d.right u)
    {A B : ℝ → ℂ} {a : ℝ} (ha : 0 < a) (hlt : a < 1)
    (one : ImproperProfile d.domain d.graph 1 A) (small : ImproperProfile d.domain d.graph a B)
    (vertical : ∀ᶠ ξ in 𝓝 (0:E₄), VerticalLimits F N L P Q R S (A 0) (B 0) ξ)
    (samples : ∀ᶠ ξ in 𝓝 (0:E₄), sampleRows N L P Q R S (A 0) (B 0) ξ)
    (tangent : ∀ t ∈ nonzeroArc A B, TangentLimits F N L P Q R S A B t) :
    ∀ᶠ j in atTop, g (F.seed j) ≠ 0 :=
  chord_cap_exclusion hK hL eq fact hP hQ hS d pc
    (show (8:ℝ)/9 ∈ Ioo (0:ℝ) 1 from ⟨by norm_num, by norm_num⟩) env hu bend
    ha hlt one small vertical samples tangent

example {K L : Set E₆} {ρ : ℂ} {N : NormalSweep K E₄ ρ} {F : CapFrame E₆}
    {f g : (E₆ →L[ℝ] ℂ) → ℂ}
    (hK : Body K) (hL : Body L) (fact : Matheron.Liu.Factorization K L f g)
    (d : ChordSides) {C α u : ℝ} (pc : 0 < C) (hα : α ∈ Ioo (0:ℝ) 1)
    (env : ∀ s > 0, d.left s + d.right s ≤ C * max 1 (s ^ α))
    (hu : u ∈ Ioc (0:ℝ) 1) (bend : u*(d.left 1+d.right 1) < d.left u+d.right u)
    {A B : ℝ → ℂ} {a : ℝ} (ha : 0 < a) (hlt : a < 1)
    (one : ImproperProfile d.domain d.graph 1 A) (small : ImproperProfile d.domain d.graph a B)
    {p q r s : ℂ} (hp : p ≠ 0) (hs : s ≠ 0) (balance : p*r = q*s)
    (tangent : ∀ t ∈ insert 0 (nonzeroArc A B),
      CapLimits F N L (fun j => t • F.tangent j)
        (fun _ => p) (fun _ => q) (fun _ => r) (fun _ => s)
        (fun u => A ((u:ℝ)*t)) (fun u => B ((u:ℝ)*t))) :
    ∀ᶠ j in atTop, g (F.seed j) ≠ 0 :=
  balanced_cap_exclusion hK hL fact d pc hα env hu bend ha hlt one small hp hs balance tangent

open Matheron.Contact.Tangential

example {W C R q : ℝ} {K : Set (ℝ × SliceSpace)}
    (k : IsCompact K) (v : Convex ℝ K)
    (n : ∀ x ∈ Icc 0 W, (level K x).Nonempty)
    (hc : 0 ≤ C) (hR : Real.pi ≤ R) (wide : 2*R+2*Real.pi ≤ W) (hq : q < 1)
    (env : ∀ x, R ≤ depth W x → density K x ≤ C*(depth W x)^q) :
    ‖middle (density K) R (W-R)‖ ≤ Real.pi^2 * (63 + 62/(1-q)) * C * R^(q-1) :=
  lifted_middle k v n hc hR wide hq env

example {W C R q L : ℝ} {D : SlabChart} (v : D.Valid W q C L)
    (hc : 0 ≤ C) (hR : Real.pi ≤ R) (wide : 2*R+2*Real.pi ≤ W) (hq : q < 1) :
    ‖pairedBlock D.body (complexWeight D.exponent) W R‖ ≤
      4 * (edgeCost q * (weightCeiling L*C)) * R^(q-1) :=
  v.bound hc hR wide hq

example {q C T : ℝ} (hq : q ∈ Ico (0:ℝ) 1) (hc : 0 ≤ C) (ht : 0 ≤ T) :
    ∃ D ≥ 0, ∀ {d r u : ℝ}, 1 ≤ d → 0 ≤ r → r ≤ d + T*|u| →
      |u| ≤ C * max 1 (r^q) → |u| ≤ D*d^q :=
  inclined_chord hq hc ht

example (d : ChordSides) {C α u a : ℝ} (pc : 0 < C) (hα : α ∈ Ioo (0:ℝ) 1)
    (env : ∀ s > 0, d.left s + d.right s ≤ C * max 1 (s ^ α))
    (hu : u ∈ Ioc (0:ℝ) 1) (bend : u*(d.left 1+d.right 1) < d.left u+d.right u)
    (ha : 0 < a) (hlt : a < 1) :
    ∃ t : ℝ, ∀ {K L : Set E₆} {ρ : ℂ} {N : NormalSweep K E₄ ρ} {F : CapFrame E₆}
      {f g : (E₆ →L[ℝ] ℂ) → ℂ} {p q r s : ℂ},
      Body K → Body L → Matheron.Liu.Factorization K L f g → p ≠ 0 → s ≠ 0 → p*r = q*s →
      CapApproximation F N L d a t p q r s → ∀ᶠ j in atTop, g (F.seed j) ≠ 0 := by
  obtain ⟨t,h⟩ := d.one_segment pc hα env hu bend ha hlt
  exact ⟨t,h (E := E₄) (X := E₆)⟩

example {K : Set E₆} (hK : Body K) (z : E₆ →L[ℝ] ℂ) (u : E₆) (w : ℂ)
    (small : ∀ x ∈ K, ‖z x‖ ≤ 1/4) (hit : exponentialTransform K (z + w • Liu.axis u) = 0) :
    |w.re| ≤ 512*|w.im| ∧ ‖w‖ ≤ 513*|w.im| :=
  Liu.sector_six hK z u w small hit

example {K L : Set E₆} {f g : (E₆ →L[ℝ] ℂ) → ℂ} {z : ℕ → (E₆ →L[ℝ] ℂ)}
    (hK : Body K) (hL : Body L) (fact : Liu.Factorization K L f g)
    (data : AlignedProfile K L z) : ¬ ∀ i, g (z i) = 0 :=
  data.excludes hK hL fact

end

section
open Matheron.Boundary
open scoped RealInnerProductSpace
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
variable {J : Set (E₂ × E₂)} {T : Set E₂} {a u y s d : E₂}

example (base : Body (Prod.fst '' J)) (k : IsCompact J) (v : Convex ℝ J)
    (ha : a ∈ Prod.fst '' J) (top : ∀ x ∈ Prod.fst '' J, ⟪u,x⟫ ≤ ⟪u,a⟫)
    (two : (sliceAt J a).Nontrivial)
    (hy : y ∈ Prod.fst '' J) (full : (interior (sliceAt J y)).Nonempty) :
    ∃ c > (0:ℝ), ∀ t : ℝ, 2 ≤ t → c ≤ t * areaMean J u t :=
  single_contact base k v (by rw [finrank_euclideanSpace_fin]) ha top two hy full

example (base : Body (Prod.fst '' J)) (k : IsCompact J)
    (kt : IsCompact T) (nt : T.Nonempty) (all : fits J T)
    (plus : tightFace J T u s) (minus : tightFace J T (-u) d)
    (mp : detectable J T u) (mm : detectable J T (-u)) :
    ∃ μ : Measure ↥(frontier T), IsProbabilityMeasure μ ∧ ∀ w : E₂ →L[ℝ] ℂ,
      phaseCancels J u s d w → (∫ z, Complex.exp (w z) ∂μ) = 0 :=
  phase_law base k kt nt all plus minus mp mm

example (base : Body (Prod.fst '' J)) (k : IsCompact J)
    (kt : IsCompact T) (all : fits J T) (plus : tightFace J T u s) (w : E₂ →L[ℝ] ℂ) :
    Filter.Tendsto (phaseMean J u s w) Filter.atTop (nhds (∫ z in T, Complex.exp (w z))) :=
  plus.phase_limit base k kt all w

example {ℓ : E₂ →L[ℝ] ℂ}
    (base : Body (Prod.fst '' J)) (k : IsCompact J) (v : Convex ℝ J)
    (hy : y ∈ Prod.fst '' J) (full : (interior (sliceAt J y)).Nonempty)
    (kt : IsCompact T) (vt : Convex ℝ T) (o : 0 ∈ T) (two : T.Nontrivial)
    (area : 0 < volume.real (sweep T a 1)) (all : fits J T)
    (plus : tightFace J T u s) (minus : tightFace J T (-u) d)
    (axis : ∀ z ∈ T, ℓ z = 0) :
    ∀ z : ℂ, ¬ phaseCancels (sweep J (0,a) 1) u s d (z • ℓ) :=
  fun z => no_transverse_cancellation base k v (by rw [finrank_euclideanSpace_fin])
    hy full kt vt o two area all plus minus fun x hx => by simp [axis x hx]

end

run_cmd Lean.Elab.Command.liftCoreM auditMatheron
