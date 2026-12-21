import OneInterior
import ContactSegments
import GridReduction
import OppositeFibres

/-! Reduction to transverse nondegenerate segments. The rational
identity below is required only for real covectors near zero, with independent
exceptional slopes for each argument. No division at a zero is used. -/
open Set MeasureTheory Filter Polynomial Matheron.Contact Matheron.Boundary
open scoped Pointwise Topology
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "W" => ((X × X) →L[ℝ] ℝ)
variable {I J : Set (X × X)} {F : Family I} {G : Family J}

theorem thin_row (i : F.idx) (small : ¬ (interior (F.sets i)).Nonempty)
    {T : Set X} (thin : ¬ (interior T).Nonempty) (body : Body (F.sets i + T)) :
    ∃ a : X, a ≠ 0 ∧ F.sets i = rod a := by
  have zero : 0 ∈ F.sets i := (F.shape i).zero_mem_of_symmetric fun y hy => by
    change -y ∈ (F.shape i : Set X)
    rw [← F.symmetric i]
    exact neg_mem_neg.mpr hy
  have two : (F.sets i).Nontrivial := by
    by_contra fail
    have eq : F.sets i = 0 := by
      ext x
      exact ⟨fun hx => (not_nontrivial_iff.mp fail) hx zero,
        fun hx => (show x = 0 from hx).symm ▸ zero⟩
    exact thin (by simpa only [eq,zero_add] using body.full)
  obtain ⟨a,na,eq⟩ := thin_sweep (by simp : Module.finrank ℝ X = 2)
    (F.shape i).isCompact (F.shape i).convex zero (F.symmetric i) small two
  change F.sets i = sweep {-a} (a+a) 1 at eq
  refine ⟨a,na,?_⟩
  have endpt : a ∈ F.sets i := by
    rw [eq]
    exact ⟨1,⟨zero_le_one,le_rfl⟩,mem_singleton_iff.mpr (by rw [one_smul]; abel)⟩
  apply Subset.antisymm
  · rw [eq]
    rintro x ⟨t,ht,hit⟩
    refine ⟨1-t,t,sub_nonneg.mpr ht.2,ht.1,sub_add_cancel _ _,?_⟩
    rw [← sub_add_cancel x (t • (a+a)),mem_singleton_iff.mp hit]
    module
  apply (F.shape i).convex.segment_subset _ endpt
  rw [← F.symmetric i]
  exact neg_mem_neg.mpr endpt

/-- Each row and column has a nonzero generator chosen independently
of its partner. Every cross-determinant is nonzero. -/
def TransverseSegments (F : Family I) (G : Family J) : Prop :=
  ∃ (A : F.idx → X) (B : G.idx → X),
    (∀ i, A i ≠ 0 ∧ F.sets i = rod (A i)) ∧
    (∀ j, B j ≠ 0 ∧ G.sets j = rod (B j)) ∧ ∀ i j, wedge (A i) (B j) ≠ 0

theorem CentredGrid.thin_rods (grid : CentredGrid F G)
    (hf : ∀ i, ¬ (interior (F.sets i)).Nonempty)
    (hg : ∀ j, ¬ (interior (G.sets j)).Nonempty) : TransverseSegments F G := by
  obtain ⟨s,hs⟩ := (dense_of_mem_residual F.generic).nonempty
  obtain ⟨t,ht⟩ := (dense_of_mem_residual G.generic).nonempty
  let i₀ : F.idx := (⟨s,hs⟩,⟨1,abs_one⟩)
  let j₀ : G.idx := (⟨t,ht⟩,⟨1,abs_one⟩)
  choose A ha using fun i => thin_row i (hf i) (hg j₀) (grid.body i j₀)
  choose B hb using fun j => thin_row j (hg j) (hf i₀) (by rw [add_comm]; exact grid.body i₀ j)
  refine ⟨A,B,ha,hb,fun i j bad => ?_⟩
  have pos := Liu.vol_pos (grid.body i j)
  rw [(ha i).2,(hb j).2,rod_area,bad] at pos
  simp at pos

/-- A recurrent section realizes the same rational function on
infinitely many distinct slopes. The leading forms may have common zeros. -/
def SlopeGerm (F : Family I) (H : Set X → W → ℂ) : Prop :=
  ∀ᶠ w in 𝓝 (0:W), ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧ ∃ E : Set ℝ, E.Finite ∧
    ∀ i, F.slope i ∉ E →
      H (F.sets i) w * Q.eval (F.slope i : ℂ) =
        H (F.sets i) (-w) * P.eval (F.slope i : ℂ)

theorem SlopeGerm.cross {H : Set X → W → ℂ} (law : SlopeGerm F H)
    {i k : F.idx} (ri : Recurs F.slope F.sets i) (rk : Recurs F.slope F.sets k) :
    ∀ᶠ w in 𝓝 (0:W), H (F.sets i) w * H (F.sets k) (-w) =
      H (F.sets i) (-w) * H (F.sets k) w := by
  filter_upwards [law] with w data
  obtain ⟨P,Q,nz,E,fin,eval⟩ := data
  have identity (j : F.idx) (rep : Recurs F.slope F.sets j) :
      C (H (F.sets j) w) * Q = C (H (F.sets j) (-w)) * P := by
    unfold Recurs at rep
    refine eq_of_infinite_eval_eq _ _ ((Set.Infinite.image
      Complex.ofReal_injective.injOn (rep.sdiff fin)).mono ?_)
    rintro _ ⟨r,⟨⟨l,same,rfl⟩,out⟩,rfl⟩
    change (C _ * Q).eval _ = (C _ * P).eval _
    rw [eval_mul,eval_mul,eval_C,eval_C]
    simpa only [show F.sets l = F.sets j from same] using eval l out
  apply Polynomial.C_injective
  apply mul_right_cancel₀ nz
  rw [map_mul,map_mul]
  linear_combination C (H (F.sets k) (-w)) * identity i ri -
    C (H (F.sets i) (-w)) * identity k rk

/-- Comparison by a segment is required only for the actual vertical
sums on the two grids. -/
def sectionLaplace (J : Set (X × X)) (S : Set X) (w : W) :=
  Fibre.laplace (verticalSum J S) (Complex.ofRealCLM.comp w)

def SegmentPair (F : Family I) : Prop :=
  ∃ i k : F.idx, Recurs F.slope F.sets i ∧ Recurs F.slope F.sets k ∧
    ∃ a : X, a ≠ 0 ∧ F.sets k = F.sets i + rod a

def SegmentComparison (F : Family I) (J : Set (X × X)) : Prop :=
  ∀ (i k : F.idx) (a : X), a ≠ 0 → F.sets k = F.sets i + rod a →
    ∃ᶠ w in 𝓝 (0:W), sectionLaplace J (F.sets i) w * sectionLaplace J (F.sets i + rod a) (-w) ≠
      sectionLaplace J (F.sets i) (-w) * sectionLaplace J (F.sets i + rod a) w

theorem SlopeGerm.no_segment (law : SlopeGerm F (sectionLaplace J))
    (cmp : SegmentComparison F J) : ¬ SegmentPair F := by
  rintro ⟨i,k,ri,rk,a,na,eq⟩
  have same := law.cross ri rk
  rw [eq] at same
  exact (cmp i k a na eq) (same.mono fun _ h ne => ne h)

/-- For a finite set of shapes, all exceptional slopes together are
finite. It suffices to find a segment extension after each finite deletion. -/
theorem segmentPair_of_cofinite (few : (range F.sets).Finite)
    (find : ∀ E : Set ℝ, E.Finite → ∃ i k : F.idx, F.slope i ∉ E ∧ F.slope k ∉ E ∧
      ∃ a : X, a ≠ 0 ∧ F.sets k = F.sets i + rod a) : SegmentPair F := by
  let S (A : Set X) := F.slope '' {i | F.sets i = A}
  let bad := {A ∈ range F.sets | (S A).Finite}
  have fin : (⋃ A ∈ bad, S A).Finite :=
    (few.subset (show bad ⊆ range F.sets from fun _ h => h.1)).biUnion fun _ h => h.2
  obtain ⟨i,k,hi,hk,hit⟩ := find _ fin
  have rep (l : F.idx) (hl : F.slope l ∉ ⋃ A ∈ bad, S A) : Recurs F.slope F.sets l := by
    intro small
    exact hl (mem_iUnion₂.mpr ⟨F.sets l,⟨⟨l,rfl⟩,small⟩,l,rfl,rfl⟩)
  exact ⟨i,k,rep _ hi,rep _ hk,hit⟩

theorem CentredGrid.segments_of_comparison (grid : CentredGrid F G)
    (f : SlopeGerm F (sectionLaplace J)) (g : SlopeGerm G (sectionLaplace I))
    (cf : SegmentComparison F J) (cg : SegmentComparison G I)
    (left : ∀ i, (interior (F.sets i)).Nonempty → SegmentPair G)
    (right : ∀ j, (interior (G.sets j)).Nonempty → SegmentPair F) :
    TransverseSegments F G :=
  grid.thin_rods (fun i h => g.no_segment cg (left i h)) (fun j h => f.no_segment cf (right j h))

end Matheron.DoubleTilt
