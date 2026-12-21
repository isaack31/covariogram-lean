import PhysicalScales
import ScaleMinima
import FixedSpectrum
import EllipseTest
import HigherBand

/-! On a physical grid outside the paired-minimum criterion, a
fixed nonzero shape forces polygonality on both sides. -/
open Set Filter Matheron.FourRays Matheron.Boundary Matheron.Liu Matheron.Contact Matheron.Mean
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "Z" => (E₆ →L[ℝ] ℂ)
local notation "Coords" => ((X × X) × X)
local notation "Frame" => (E₆ ≃L[ℝ] (X × EuclideanSpace ℝ (Fin 4)))

local notation "Y" => EuclideanSpace ℝ (Fin 4)

variable {I J : Set (X × X)} {P Q : Set E₆} {p q : E₆} {π : E₆ →ₗ[ℝ] X}
    {A B : Frame} {φ : E₆ ≃L[ℝ] Coords}


variable {K L : Set E₆} {f g : Z → ℂ} {m : ℕ → ℕ}

def Family.Points (F : Family I) := ∀ i, F.sets i = 0

/-- A fixed model cannot account for every shape on the other side.
If it has positive extent, both families consist of finite hulls. -/
structure FixedCase (F : Family I) (G : Family J) : Prop where
  fixed : F.Fixed
  varies : ¬ G.Fixed
  mismatch : ∀ i, ¬ G.DilatesOf (F.sets i)
  shared : ∀ i j, SharedLines (G.sets j) (F.sets i + G.sets j)
  variation : ∀ i j, F.sets i = 0 → ¬ PlaneTest (G.sets j)
  full : ∀ i j, (interior (F.sets i)).Nonempty ∨ (interior (G.sets j)).Nonempty
  shapes : F.Points ∨ F.Polygonal ∧ G.Polygonal

theorem FixedCase.no_four {F : Family I} {G : Family J} (h : FixedCase F G)
    (i : F.idx) (j : G.idx) (wide : Body (G.sets j)) (body : Body (F.sets i + G.sets j)) :
    ¬ FourHull (F.sets i + G.sets j) :=
  (h.shared i j).no_four_hull wide body

theorem FixedCase.point_case {F : Family I} {G : Family J} (h : FixedCase F G)
    (point : F.Points) (full : ∀ i j, Body (F.sets i + G.sets j)) (j : G.idx) :
    Body (G.sets j) ∧ SharedLines (G.sets j) (G.sets j) ∧
      ¬ FourHull (G.sets j) ∧ ¬ Ellipse (G.sets j) := by
  obtain ⟨s,hs⟩ := (dense_of_mem_residual F.generic).nonempty
  let i := F.plus ⟨s,hs⟩
  have shape := full i j
  have lines := h.shared i j
  rw [point i,zero_add] at shape lines
  exact ⟨shape,lines,lines.no_four_hull shape shape,lines.no_ellipse⟩

/-- Only one boundary law is needed for the entire branch.
The band index is fixed across all nonzero directions of this section. -/
theorem FixedCase.higher_band {F : Family I} {G : Family J} (h : FixedCase F G)
    (point : F.Points) (full : ∀ i j, Body (F.sets i + G.sets j)) (j : G.idx)
    (bad : ¬ FiniteHull (G.sets j)) :
    ∃ (L : Spectrum.RadialLaw (G.shape j)) (μ : MeasureTheory.Measure ↥(frontier (G.sets j))),
      MeasureTheory.IsProbabilityMeasure μ ∧ ∃ n, 0 < n ∧ VanishesOn L μ n := by
  obtain ⟨body,lines,_⟩ := h.point_case point full j
  have np : Spectrum.Nonpolygon (G.shape j) := ⟨body,G.symmetric j,bad⟩
  obtain ⟨L,br⟩ := Spectrum.strict_law np.body np.sym np.infinite
  obtain ⟨μ,prob,n,van⟩ := common_band np L br lines
  exact ⟨L,μ,prob,n,van.higher np,van⟩

def RemainingCases (F : Family I) (G : Family J) :=
  FixedCase F G ∨ FixedCase G F ∨
    (¬ F.Fixed ∧ ¬ G.Fixed ∧ F.Polygonal ∧ G.Polygonal)

/-- Resolving the planar first-variation inequality would force
finite convex hulls on both sides, even if a family is constant. -/
theorem RemainingCases.finite_of_variation {F : Family I} {G : Family J}
    (h : RemainingCases F G) (grid : CentredGrid F G)
    (test : ∀ C : Set X, Body C → -C = C → ¬ FourHull C → PlaneTest C) :
    ¬ F.Points ∧ ¬ G.Points ∧ F.Polygonal ∧ G.Polygonal := by
  have fixed {A : Set (X × X)} {H : Family A} (p : H.Points) : H.Fixed := by
    intro i j
    exact SetLike.ext' ((p i).trans (p j).symm)
  have no {A B : Set (X × X)} {H : Family A} {N : Family B}
      (k : FixedCase H N) (full : ∀ i j, Body (H.sets i + N.sets j)) : ¬ H.Points := by
    intro pt
    obtain ⟨s,hs⟩ := (dense_of_mem_residual H.generic).nonempty
    obtain ⟨t,ht⟩ := (dense_of_mem_residual N.generic).nonempty
    let j := N.plus ⟨t,ht⟩
    obtain ⟨body,_,bad,_⟩ := k.point_case pt full j
    exact k.variation (H.plus ⟨s,hs⟩) j (pt _) (test _ body (N.symmetric j) bad)
  rcases h with a|b|⟨f,g,p,q⟩
  · have u := no a grid.body
    exact ⟨u,mt fixed a.varies,a.shapes.resolve_left u⟩
  · have v := no b (fun j i => by rw [add_comm]; exact grid.body i j)
    exact ⟨mt fixed b.varies,v,(b.shapes.resolve_left v).symm⟩
  exact ⟨mt fixed f,mt fixed g,p,q⟩

private theorem test_fixed {F : Family I} {G : Family J}
    (alt : ∀ i j, ContactAlternative (F.sets i) (G.sets j))
    (ok : ∀ j, F.DilatesOf (G.sets j) → F.ScaledCopies (G.sets j))
    (exclude : ∀ j, ¬ F.ScaledCopies (G.sets j))
    (fixed : G.Fixed) (vary : ¬ F.Fixed)
    (shared : ∀ i j, SharedLines (F.sets j) (G.sets i + F.sets j) ∧
      (G.sets i = 0 → ¬ PlaneTest (F.sets j)) ∧
      ((interior (G.sets i)).Nonempty ∨ (interior (F.sets j)).Nonempty)) : FixedCase G F := by
  have mismatch (j) : ¬ F.DilatesOf (G.sets j) := mt (ok j) (exclude j)
  refine ⟨fixed,vary,mismatch,fun i j => (shared i j).1,fun i j => (shared i j).2.1,
    fun i j => (shared i j).2.2,?_⟩
  have hull : G.Polygonal := by
    intro j
    by_contra bad
    exact mismatch j fun i => propagate (alt i j).swap bad
  by_cases z : G.Points
  · exact Or.inl z
  obtain ⟨j,nj⟩ := not_forall.mp z
  refine Or.inr ⟨hull,fun i => ?_⟩
  have h := (alt i j).swap.spread ((G.shape j).nonempty.add (F.shape i).nonempty) nj (hull j)
  rw [add_comm] at h
  exact h.left (F.shape i).convex (G.shape j).convex (G.shape j).isCompact (G.shape j).nonempty

theorem RayGrid.remaining
    {F : Family (plot (rowMap φ) (fibreMap φ) P p)}
    {G : Family (plot (colMap φ) (fibreMap φ) Q q)}
    (rows : RayGrid K f g p q m φ F G) (hK : Body K) (hL : Body L)
    (fac : Factorization K L f g) (split : PlaneOverlap K L P Q) (fail : ¬ Splits (K-K))
    (hp : p ∈ P) (hq : q ∈ Q) (hk : StrictMono m)
    (ma : ∀ z, (A z).1 = (φ z).1.1) (mb : ∀ z, (B z).1 = (φ z).1.2)
    (ka : ∀ z, (φ z).1.1 = 0 ↔ z ∈ directions Q) (kb : ∀ z, (φ z).1.2 = 0 ↔ z ∈ directions P)
    (uf : UniformExpansion (recentered f p) {i | ∀ z ∈ directions P, i z = 0})
    (ug : UniformExpansion (recentered g q) {i | ∀ z ∈ directions Q, i z = 0})
    (areas : ContactAreas K P Q) (outside : ¬ PairedMinima P Q)
    (lines : LinesAtContacts K P Q) (rev : LinesAtContacts K Q P)
    (tf : Tracked K P Q (rowMap φ) (fibreMap φ) p F)
    (tg : Tracked K Q P (colMap φ) (fibreMap φ) q G)
    (grid : CentredGrid F G) : RemainingCases F G := by
  have kp := split.1.left.1
  have kq := split.1.right.1
  have deny := mt (paired_of_local hK hL fac split fail uf ug areas) outside
  have alt := rows.alternative hK fac hk grid
  have polym := rows.polygonal hK fac hk grid
  obtain ⟨a,b,ea,eb,rays⟩ := rows
  have ba (z) (hz : z ∈ P) : (φ (z-p)).1 = (rowMap φ (z-p),0) :=
    Prod.ext rfl ((kb _).mpr (Submodule.subset_span ⟨z,hz,p,hp,rfl⟩))
  have bb (z) (hz : z ∈ Q) : (φ (z-q)).1 = (0,colMap φ (z-q)) :=
    Prod.ext ((ka _).mpr (Submodule.subset_span ⟨z,hz,q,hq,rfl⟩)) rfl
  have hq' (w : X) : φ.symm ((0,0),w) ∈ directions Q :=
    (ka _).mp (by rw [φ.apply_symm_apply])
  have hp' (w : X) : φ.symm ((0,0),w) ∈ directions P :=
    (kb _).mp (by rw [φ.apply_symm_apply])
  by_cases left : F.Fixed
  · have right : ¬ G.Fixed := fun h => outside (paired_of_fixed hp hq kp kq ma mb ka kb left h)
    have expan : UniformExpansion (recentered f p) (pencil (second φ)) := by
      refine restrict_expansion uf (fun u z hz => ?_)
      rw [second,ContinuousLinearMap.adjoint_inner_left]
      change ⟪u,(φ z).1.2⟫ = 0
      rw [(kb z).mpr hz,inner_zero_right]
    have ok (i) (copy : G.DilatesOf (F.sets i)) : G.ScaledCopies (F.sets i) :=
      scaled_of_dilates hK fac.analyticB fac.typeB hk expan (F.symmetric i) copy
        (fun j => by rw [add_comm]; exact grid.body i j)
        b eb (fun j => (rays i j).flip)
    have exclude (i) (s : G.ScaledCopies (F.sets i)) : False :=
      deny (.inr (local_of_scaled kp mb ma kb ka (fun y => (0,y)) (fun x => (x,0))
        bb ba (fun w => ⟨hp' w,hq' w⟩) left i s))
    have share := fixed_spectrum hK split.1.sum kp split.1.left.2.1 kq split.1.right.2.1
      split.2.2.1 split.2.2.2.1 hp ma ka kb (fun x => (x,0)) (fun y => (0,y))
      ba bb (fun w => ⟨hp' w,hq' w⟩) left tg areas fail lines
    exact .inl (test_fixed (fun j i => (alt i j).swap) ok exclude left right share)
  by_cases right : G.Fixed
  · have expan : UniformExpansion (recentered g q) (pencil (first φ)) := by
      refine restrict_expansion ug (fun u z hz => ?_)
      rw [first,ContinuousLinearMap.adjoint_inner_left]
      change ⟪u,(φ z).1.1⟫ = 0
      rw [(ka z).mpr hz,inner_zero_right]
    have ok (j) (copy : F.DilatesOf (G.sets j)) : F.ScaledCopies (G.sets j) :=
      scaled_of_dilates hK fac.analyticA fac.typeA hk expan (G.symmetric j) copy
        (fun i => grid.body i j) a ea (fun i => rays i j)
    have exclude (j) (s : F.ScaledCopies (G.sets j)) : False :=
      deny (.inl (local_of_scaled kq ma mb ka kb (fun x => (x,0)) (fun y => (0,y))
        ba bb (fun w => ⟨hq' w,hp' w⟩) right j s))
    have share := fixed_spectrum hK (split.1.sum.trans (add_comm _ _))
      kq split.1.right.2.1 kp split.1.left.2.1 split.2.1
      (by rw [commonPlane,inf_comm]; exact split.2.2.2.1) hq mb kb ka (fun y => (0,y)) (fun x => (x,0))
      bb ba (fun w => ⟨hq' w,hp' w⟩) right tf (reverse_areas areas) fail rev
    exact .inr (.inl (test_fixed alt ok exclude right left share))
  exact .inr (.inr ⟨left,right,polym left right⟩)

end Matheron.DoubleTilt
