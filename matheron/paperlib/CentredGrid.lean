import SectionCentres
import PositiveContacts

/-! The two centred families are chosen on the very same rays as the
matrix, after one residual restriction. Both signs remain available. -/

open Set Filter Matheron.Boundary Matheron.Liu Matheron.Contact Matheron.Mean
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "Z" => (E₆ →L[ℝ] ℂ)
local notation "Coords" => ((X × X) × X)
local notation "Frame" => (E₆ ≃L[ℝ] (X × EuclideanSpace ℝ (Fin 4)))

variable {I J : Set (X × X)} {R : Set ℝ}

/-- The shape is fixed once per base point, not once per normal. -/
structure Family (I : Set (X × X)) where
  slopes : Set ℝ
  generic : slopes ∈ residual ℝ
  point : Rays slopes → X
  exposed : Exposes I slopes point
  shape : Rays slopes → Figure
  shift : Rays slopes → X
  section_eq : ∀ i, sliceAt I (point i) = (shape i : Set X) + {shift i}
  symmetric : ∀ i, -(shape i : Set X) = shape i
  same : ∀ i j, point i = point j → shape i = shape j

abbrev Family.idx (F : Family I) := Rays F.slopes
def Family.slope (F : Family I) (i : F.idx) : ℝ := i.1
def Family.sets (F : Family I) (i : F.idx) : Set X := F.shape i

theorem Family.many (F : Family I) : ¬ (range F.slope).Countable := by
  intro small
  apply residual_uncountable F.generic
  apply small.mono
  intro t ht
  exact ⟨(⟨t,ht⟩,⟨1,abs_one⟩),rfl⟩

private theorem restrict_family {π σ : E₆ →ₗ[ℝ] X} {A : Frame} {P : Set E₆} {p : E₆}
    (k : IsCompact (plot π σ P p)) (v : Convex ℝ (plot π σ P p))
    (ma : ∀ z, (A z).1 = π z) (cen : GenericCentres (A '' P))
    {z : Rays R → X} (hr : R ∈ residual ℝ) (ex : Exposes (plot π σ P p) R z) :
    ∃ (F : Family (plot π σ P p)) (i : F.idx → Rays R),
      (∀ a, F.slope a = ((i a).1 : ℝ)) ∧ ∀ a, F.point a = z (i a) := by
  obtain ⟨D,hd,good⟩ := eventually_iff_exists_mem.mp cen
  let i : Rays (R ∩ D) → Rays R := fun t => (⟨t.1,t.1.property.1⟩,t.2)
  let y := z ∘ i
  have pick (x : ↥(range y)) : ∃ (C : Figure) (a : X),
      sliceAt (plot π σ P p) x = (C : Set X) + {a} ∧ -(C : Set X) = C := by
    obtain ⟨_,⟨s,rfl⟩⟩ := x
    obtain ⟨u,peak,sym⟩ := good s.1 s.1.property.2 s.2 s.2.ne
    have centred := centre_in_plot ma peak sym (ex (i s)).2.1
    have ne : (sliceAt (plot π σ P p) (z (i s))).Nonempty := by
      obtain ⟨⟨a,b⟩,h,e⟩ := (ex (i s)).1
      exact ⟨b,by rw [← e]; exact h⟩
    exact centre_shape (sliceAt_compact k _) (slice_convex v _) ne centred
  choose C a h using pick
  let j : Rays (R ∩ D) → ↥(range y) := fun s => ⟨y s,s,rfl⟩
  refine ⟨⟨R ∩ D,inter_mem hr hd,y,fun s => ex (i s),C ∘ j,a ∘ j,
    fun s => (h (j s)).1,fun s => (h (j s)).2,?_⟩,i,fun _ => rfl,fun _ => rfl⟩
  exact fun s t eq => congrArg C (Subtype.ext eq)

/-- This data includes no restriction on the number of shapes. -/
structure CentredGrid (F : Family I) (G : Family J) : Prop where
  body : ∀ i j, Body (F.sets i + G.sets j)
  polynomials : ∃ d e, SlopeProduct F.slope G.slope F.sets G.sets d e

theorem CentredGrid.symmetry (F : Family I) (G : Family J) (i : F.idx) (j : G.idx) :
    -(F.sets i + G.sets j) = F.sets i + G.sets j := by
  rw [neg_add,Family.sets,Family.sets,F.symmetric,G.symmetric]

variable {P Q K L : Set E₆} {p q : E₆} {f g : Z → ℂ}

/-- For a nonsplit body, the two expansions supply the actual centred
matrix, including full-dimensionality of every sum. -/
theorem centred_of_overlap (hK : Body K) (hL : Body L) (fac : Factorization K L f g)
    (split : PlaneOverlap K L P Q) (no : ¬ Splits K) (hp : p ∈ P) (hq : q ∈ Q)
    (uf : UniformExpansion (recentered f p) {i | ∀ z ∈ directions P, i z = 0})
    (ug : UniformExpansion (recentered g q) {i | ∀ z ∈ directions Q, i z = 0}) :
    ∃ (φ : E₆ ≃L[ℝ] Coords) (A B : Frame),
      (∀ z, (A z).1 = (φ z).1.1) ∧ (∀ z, (B z).1 = (φ z).1.2) ∧
      (∀ z, (φ z).1.1 = 0 ↔ z ∈ directions Q) ∧ (∀ z, (φ z).1.2 = 0 ↔ z ∈ directions P) ∧
      let U := plot (rowMap φ) (fibreMap φ) P p
      let V := plot (colMap φ) (fibreMap φ) Q q
      Chart K U V φ (p+q) ∧ ∃ (F : Family U) (G : Family V), CentredGrid F G := by
  obtain ⟨φ,A,B,ma,mb,ka,kb,k,ci,l,cj,chart,d,e,R,S,z,w,hr,hs,ex,ey,full,pol⟩ :=
    overlap_frames hK hL fac split hp hq uf ug
  obtain ⟨ca,cb⟩ := frame_centres hK hL fac split no hp hq (A := A) (B := B) uf ug
    (by intro a; rw [ma]; exact ka a) (by intro a; rw [mb]; exact kb a)
  obtain ⟨F,i,xi,zi⟩ := restrict_family k ci ma ca hr ex
  obtain ⟨G,j,yj,wj⟩ := restrict_family l cj mb cb hs ey
  have a (s) : sliceAt (plot (rowMap φ) (fibreMap φ) P p) (z (i s)) = (F.shape s : Set X) + {F.shift s} := by
    rw [← zi,F.section_eq]
  have b (t) : sliceAt (plot (colMap φ) (fibreMap φ) Q q) (w (j t)) = (G.shape t : Set X) + {G.shift t} := by
    rw [← wj,G.section_eq]
  refine ⟨φ,A,B,ma,mb,ka,kb,chart,F,G,fun s t => ?_,d,e,?_⟩
  · have h := full (i s) (j t)
    rw [a,b] at h
    exact translated_body (A := F.shape s) (B := G.shape t) h
  · have grid := (pol i j F.shape G.shape F.shift G.shift a b).1
    rw [funext xi,funext yj]
    exact grid

end Matheron.DoubleTilt
