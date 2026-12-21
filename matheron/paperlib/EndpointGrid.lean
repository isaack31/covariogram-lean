import EndpointResidues
import FlatSections

/-! The two rank-four summands produce full-dimensional plots. The
endpoint estimate therefore applies in either order on the very
same grid that carries the polynomial rows and the physical factors. -/
open Set MeasureTheory Filter Module Matheron.Contact Matheron.Liu
  Matheron.Boundary Matheron.Boundary.Endpoint
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "Coords" => ((X × X) × X)
variable {I J : Set (X × X)} {F : Family I} {G : Family J}
    {K P Q : Set E} {p q : E} {φ : E ≃L[ℝ] Coords}

structure FullPlot (I : Set (X × X)) : Prop where
  compact : IsCompact I
  convex : Convex ℝ I
  base_body : Body (base I)
  full : (interior I).Nonempty

theorem plot_body (hK : Body K) (sum : K = P+Q)
    (kp : IsCompact P) (vp : Convex ℝ P) (hp : p ∈ P)
    (dp : finrank ℝ (directions P) = 4) (dq : finrank ℝ (directions Q) = 4)
    {π σ : E →ₗ[ℝ] X} (ker : LinearMap.ker π = directions Q)
    (inj : ∀ x ∈ directions P, π x = 0 → σ x = 0 → x = 0) : FullPlot (plot π σ P p) := by
  obtain ⟨k,v,proj⟩ := plot_facts hK sum kp vp dq ker σ p
  refine ⟨k,v,proj,?_⟩
  let R := π.prod σ
  let H := plot π σ P p
  have hn : (affineSpan ℝ H : Set (X × X)).Nonempty :=
    ⟨_,subset_affineSpan ℝ H (mem_image_of_mem _ hp)⟩
  rw [v.interior_nonempty_iff_affineSpan_eq_top,
    ← AffineSubspace.direction_eq_top_iff_of_nonempty hn,direction_affineSpan]
  let m := R.comp (directions P).subtype
  have one : Function.Injective m := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x h
    exact Subtype.ext (inj x x.property (congrArg Prod.fst h) (congrArg Prod.snd h))
  let g : directions P ≃ₗ[ℝ] (X × X) :=
    LinearEquiv.ofInjectiveOfFinrankEq m one (by rw [finrank_prod,dp,finrank_euclideanSpace_fin])
  have incl : directions P ≤ (vectorSpan ℝ H).comap R := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    change R (x-y) ∈ vectorSpan ℝ H
    rw [show x-y = (x-p)-(y-p) by abel,map_sub]
    exact vsub_mem_vectorSpan ℝ (show R (x-p) ∈ H from ⟨x,hx,rfl⟩)
      (show R (y-p) ∈ H from ⟨y,hy,rfl⟩)
  apply top_unique
  intro w _
  obtain ⟨x,rfl⟩ := g.surjective w
  exact incl x.property

/-- This conclusion refers to three actual sections only. Other
sections need not be segments. Each area is the physical area. -/
def ExcludesResidues (F : Family I) (G : Family J) : Prop :=
  ∀ (i : F.idx) (j l : G.idx), normal l = -normal j →
    ∀ a b d : X, F.sets i = rod a → G.sets j = rod b → G.sets l = rod d →
    ∀ v : X, ∀ᶠ t : ℝ in atTop,
      ¬ Residues J (normal j) (G.shift j) (G.shift l) b d
        (volume.real (F.sets i + G.sets j)) (volume.real (F.sets i + G.sets l))
        (frequency (transverse a) v t)

theorem CentredGrid.excludes (grid : CentredGrid F G) (hj : FullPlot J) : ExcludesResidues F G := by
  intro i j l opp a b d ai bj dl v
  exact not_frequently.mp (grid.exclude_residues hj.compact hj.convex hj.base_body hj.full
    i j l opp ai bj dl v)

/-- The two generic contacts with opposite normals already belong
to the grid, with their separate translations. -/
theorem ExcludesResidues.at_slope (no : ExcludesResidues F G)
    (seg : TransverseSegments F G) (i : F.idx) (s : ↥G.slopes) :
    let j : G.idx := (s,⟨1,abs_one⟩)
    let l : G.idx := (s,⟨-1,by simp⟩)
    ∃ a b d : X, F.sets i = rod a ∧ G.sets j = rod b ∧ G.sets l = rod d ∧
      wedge a b ≠ 0 ∧ wedge a d ≠ 0 ∧
      ∀ v : X, ∀ᶠ t : ℝ in atTop,
        ¬ Residues J (normal j) (G.shift j) (G.shift l) b d
          (volume.real (F.sets i + G.sets j)) (volume.real (F.sets i + G.sets l))
          (frequency (transverse a) v t) := by
  obtain ⟨A,B,hA,hB,cross⟩ := seg
  intro j l
  exact ⟨A i,B j,B l,(hA i).2,(hB j).2,(hB l).2,cross i j,cross i l,
    no i j l (by simp [normal,j,l]) _ _ _ (hA i).2 (hB j).2 (hB l).2⟩

end Matheron.DoubleTilt
