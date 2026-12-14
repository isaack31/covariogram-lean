import CapTrace
import LensReflection

open Set Filter MeasureTheory
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

variable {D : Set Base} {r : Base → ℝ} {n τ : RealTest}

/-- A longer face forces a constant trace strictly below the maximum.
At each interior point of the face the profile is locally a function
of the normal coordinate alone. -/
theorem FirstRatio.long_face (h : FirstRatio D r) (k : IsCompact D) (b : ConcaveOn ℝ D r)
    (full : (interior D).Nonempty) (c : ContinuousOn r D)
    (nc : ∃ x ∈ D, ∃ y ∈ D, r x ≠ r y) (hn : n ≠ 0)
    (axes : ∀ u v, n u = n v → τ u = τ v → u = v)
    (wide : faceSpan D (-n) τ < faceSpan D n τ) :
    ∃ a ∈ contacts D n, ∃ d ∈ contacts D n, τ a < τ d ∧
      (∀ x ∈ contacts D n, r x = r a) ∧ (∃ z ∈ D, r a < r z) ∧
      (∀ x ∈ contacts D n, τ x ∈ Ioo (τ a) (τ d) → LayeredAt D r n x) := by
  obtain ⟨a,ha,d,hd,hi,top⟩ := face_extrema k (full.mono interior_subset) n τ
  obtain ⟨p,hp,q,hq,lo,bot⟩ := face_extrema k (full.mono interior_subset) (-n) τ
  have g : τ q-τ p < τ d-τ a := by rwa [top,bot] at wide
  have ad : τ a < τ d := by linarith only [g,(lo q hq).1]
  have e := momentEven_of_ratio (j := 1) h k full c
  have near (x) (hx : x ∈ contacts D n) (i : τ x ∈ Ioo (τ a) (τ d)) :=
    e.layered k b c full hn axes ha hd hp hq lo g hx i
  have flat := flat_trace b.1 c ha hd ad hi near
  refine ⟨a,ha,d,hd,ad,flat,?_,near⟩
  by_contra! upper
  have rp : r p = r a := (e.corner k b.1 full c axes hd hp
    (fun x hx => (hi x hx).2) (fun y hy => (lo y hy).1)).symm.trans (flat d hd)
  have rq : r q = r a := by
    symm
    refine e.corner k b.1 full c (τ := -τ) ?_ ha hq ?_ ?_
    · exact fun u v i j => axes _ _ i (by simpa using j)
    · exact fun x hx => by simpa using (hi x hx).1
    · exact fun y hy => by simpa using (lo y hy).2
  let C := {x ∈ D | r x = r a}
  have cv : Convex ℝ C := by
    intro x hx y hy u v hu hv eq
    have mem := b.1 hx.1 hy.1 hu hv eq
    have le := b.2 hx.1 hy.1 hu hv eq
    rw [hx.2,hy.2,← add_smul,eq,one_smul] at le
    exact ⟨mem,le_antisymm (upper _ mem) le⟩
  have pc : p ∈ contacts C (-n) := ⟨⟨hp.1,rp⟩,fun _ hz => hp.2 _ hz.1⟩
  have qc : q ∈ contacts C (-n) := ⟨⟨hq.1,rq⟩,fun _ hz => hq.2 _ hz.1⟩
  have bottom (z) (hz : z ∈ contacts D (-n)) : r z = r a :=
    (contact_segment cv (transverse_neg axes) pc qc (contact_value hz hp) (lo z hz)).1.2
  have nz : ∃ z ∈ D, r z ≠ r a := by
    obtain ⟨x,hx,y,hy,ne⟩ := nc
    by_contra! same
    exact ne ((same x hx).trans (same y hy).symm)
  exact wide.ne' (h.maximum_faces k b full c nz upper axes flat bottom)

/-- Separate the finite polygon argument from the analysis of lengths. -/
theorem FirstRatio.polygon_of_spans (h : FirstRatio D r) (k : IsCompact D) (cv : Convex ℝ D)
    (full : (interior D).Nonempty) (c : ContinuousOn r D) (poly : Polygonal D)
    (eq : ∀ n : RealTest, n ≠ 0 → ∀ τ : RealTest,
      (∀ u v, n u = n v → τ u = τ v → u = v) → faceSpan D n τ = faceSpan D (-n) τ) :
    ∃ o, CommonCentre D r o := by
  obtain ⟨s,sym⟩ := poly.centre k cv full eq
  let o := (1/2:ℝ) • s
  have eo : o+o = s := by unfold o;rw [← add_smul];norm_num
  exact ⟨o,(momentEven_of_ratio (j := 1) h k full c).reflect k cv full c (by rwa [eo])⟩

end Matheron.Fibre.Modes.Horizontal
