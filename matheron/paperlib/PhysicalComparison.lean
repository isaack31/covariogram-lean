import TriangleProjection
import VerticalRemoval
import PhysicalSlopes

/-! The segment comparison on a physical grid follows from irreducibility.
Neither the section nor the added segment is assumed to have interior. -/
open Set Filter Module Matheron.Contact Matheron.Boundary Matheron.Fibre Matheron.Mean
open scoped Pointwise Topology RealInnerProductSpace
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "D" => (X × X)
local notation "R" => (D →ₗ[ℝ] D)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "Coords" => (D × X)
variable {I J H : Set D} {F : Family I} {G : Family J} {r : R} {x u : X} {c : D}

variable {K P Q : Set E} {q : E} {φ : E ≃L[ℝ] Coords}

private theorem asymmetric_plot (sum : K = Q+P) (np : P.Nonempty)
    {π σ : E →ₗ[ℝ] X} (ker : ∀ z, π z = 0 ↔ z ∈ directions P)
    (sur : Function.Surjective π) (asym : ¬ HasCentre ((directions P).mkQ '' K)) (q : E) :
    ¬ HasCentre (base (plot π σ Q q)) := by
  rintro ⟨d,hd⟩
  obtain ⟨p,hp⟩ := np
  obtain ⟨b,hb⟩ := sur d
  apply asym
  let u := (directions P).mkQ (b+q+q+p+p)
  suffices h : ∀ z ∈ (directions P).mkQ '' K, u - z ∈ (directions P).mkQ '' K from
    ⟨u,fun z => ⟨h z,fun hz => sub_sub_cancel u z ▸ h _ hz⟩⟩
  unfold u
  rw [sum]
  rintro _ ⟨_,⟨y,hy,w,hw,rfl⟩,rfl⟩
  obtain ⟨_,⟨z,hz,rfl⟩,eq⟩ := (hd _).mp
    (show π (y-q) ∈ base (plot π σ Q q) from ⟨_,⟨y,hy,rfl⟩,rfl⟩)
  change π (z-q) = d - π (y-q) at eq
  have hw' : π (w-p) = 0 := (ker _).mpr (Submodule.subset_span ⟨w,hw,p,hp,rfl⟩)
  rw [map_sub,sub_eq_zero] at hw'
  rw [map_sub,map_sub] at eq
  refine ⟨z+w,⟨z,hz,w,hw,rfl⟩,?_⟩
  rw [← map_sub,← sub_eq_zero,← map_sub]
  apply LinearMap.mem_ker.mp
  rw [Submodule.ker_mkQ,← ker]
  simp only [map_sub,map_add,hw',hb,show π z = d - (π y - π q) + π q from sub_eq_iff_eq_add.mp eq]
  abel

theorem segment_comparison (hj : FullPlot J) (asym : ¬ HasCentre (base J))
    (ψ : D →ₗ[ℝ] E) (lift : Q = ψ '' J + {q})
    (inc : ∀ z : D, z.1 = 0 → ψ z ∈ directions P)
    (body : ∀ i : F.idx, ∀ j : G.idx, Body (F.sets i + G.sets j)) (no : ¬ Removable Q P) :
    SegmentComparison F J := by
  obtain ⟨s,hs⟩ := (dense_of_mem_residual G.generic).nonempty
  let j : G.idx := (⟨s,hs⟩,⟨1,abs_one⟩)
  intro i _ a na _ fail
  let H := verticalSum J (F.sets i)
  have germ : RealCross H (H + LinearMap.inr ℝ X X '' rod a) := by
    have eq : H + LinearMap.inr ℝ X X '' rod a = verticalSum J (F.sets i + rod a) := by
      unfold H verticalSum
      rw [image_add,add_assoc]
    rw [eq]
    exact fail.mono fun _ h => not_not.mp h
  have kh : IsCompact H := hj.compact.add
    ((F.shape i).isCompact.image (LinearMap.inr ℝ X X).continuous_of_finiteDimensional)
  have vh : Convex ℝ H := hj.convex.add ((F.shape i).convex.linear_image (LinearMap.inr ℝ X X))
  have full : (interior H).Nonempty := by
    obtain ⟨z,hz⟩ := (F.shape i).nonempty
    let f := Homeomorph.addRight ((LinearMap.inr ℝ X X) z)
    have sub : f '' J ⊆ H := by rintro _ ⟨w,hw,rfl⟩; exact ⟨w,hw,_,⟨z,hz,rfl⟩,rfl⟩
    apply Nonempty.mono (interior_mono sub)
    rw [← f.image_interior]
    exact hj.full.image f
  have nh : ¬ HasCentre H := by
    intro h
    apply asym
    rw [base,← verticalSum_base J (A := F.sets i) (F.shape i).nonempty]
    exact centre_of_map (f := LinearMap.fst ℝ X X) h
  obtain ⟨r,id,kill,mix,c,eq⟩ := germ.projector kh vh full nh na
  exact no (vertical_removal hj asym ψ lift inc i j (body i j) id kill na mix eq)

/-- Return to the column summand of the original six-dimensional pair. -/
theorem plot_comparison (φ : E ≃L[ℝ] Coords) (sum : K = Q+P)
    (np : P.Nonempty) (hq : q ∈ Q)
    (ka : ∀ z, (φ z).1.1 = 0 ↔ z ∈ directions Q)
    (kb : ∀ z, (φ z).1.2 = 0 ↔ z ∈ directions P)
    (asym : ¬ HasCentre ((directions P).mkQ '' K))
    (hj : FullPlot (plot (colMap φ) (fibreMap φ) Q q))
    {T : Family (plot (colMap φ) (fibreMap φ) Q q)}
    (body : ∀ i : F.idx, ∀ j : T.idx, Body (F.sets i + T.sets j)) (no : ¬ Removable Q P) :
    SegmentComparison F (plot (colMap φ) (fibreMap φ) Q q) := by
  let ψ := φ.symm.toLinearEquiv.toLinearMap.comp
    (((LinearMap.inr ℝ X X).comp (LinearMap.fst ℝ X X)).prod (LinearMap.snd ℝ X X))
  have defψ (x : D) : φ (ψ x) = ((0,x.1),x.2) := φ.apply_symm_apply _
  have sur : Function.Surjective (colMap φ) := fun y => ⟨ψ (y,0),congrArg (fun z : Coords => z.1.2) (defψ _)⟩
  have lift : Q = ψ '' plot (colMap φ) (fibreMap φ) Q q + {q} := by
    have eq (z : E) (hz : z ∈ Q) : ψ (colMap φ (z-q),fibreMap φ (z-q)) + q = z := by
      rw [← eq_sub_iff_add_eq]
      apply φ.injective
      rw [defψ,← (ka (z-q)).mpr (Submodule.subset_span ⟨z,hz,q,hq,rfl⟩)]
      rfl
    ext z
    constructor
    · exact fun hz => ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,_,rfl,eq z hz⟩
    rintro ⟨_,⟨_,⟨y,hy,rfl⟩,rfl⟩,w,hw,rfl⟩
    change ψ (colMap φ (y-q),fibreMap φ (y-q)) + w ∈ Q
    rw [mem_singleton_iff.mp hw,eq y hy]
    exact hy
  exact segment_comparison hj (asymmetric_plot sum np (π := colMap φ) kb sur asym q) ψ lift
    (fun z hz => (kb _).mp (by rw [defψ]; exact hz)) body no

/-- No enlargement by a nonzero centered segment between recurrent
shapes. Countable families need no recurrence certificate from the user. -/
structure SectionControl (F : Family I) (J : Set D) : Prop extends SectionLaw F J where
  comparison : SegmentComparison F J

theorem SectionControl.no_pair (h : SectionControl F J) : ¬ SegmentPair F :=
  h.germ.no_segment h.comparison

theorem SectionControl.no_extension (h : SectionControl F J) (few : (range F.sets).Countable)
    (i k : F.idx) {a : X} (na : a ≠ 0) : F.sets k ≠ F.sets i + rod a :=
  h.toSectionLaw.no_extension few h.comparison i k na

end Matheron.DoubleTilt
