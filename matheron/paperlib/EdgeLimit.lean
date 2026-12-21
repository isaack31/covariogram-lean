import EdgeScale
import PolygonSide
import TransformCoordinates

/-! The limiting profile on a normalized pair of parallel sides.
No hypothesis about the rest of the boundary is needed. -/
open Set MeasureTheory Filter Matheron.Liu
open scoped Real Pointwise Topology RealInnerProductSpace
noncomputable section
namespace Matheron.DoubleTilt.Turn

local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "P" => ℝ × ℝ
variable {S : Set X} {e : X ≃L[ℝ] P} {u v : X}

private theorem lower_side (f : SideFrame S e u v) (sym : -S = S) :
    ∀ x : ℝ, (x,-1) ∈ e '' S ↔ |x| ≤ 1 := by
  have neg (z : P) (hz : z ∈ e '' S) : -z ∈ e '' S := by
    obtain ⟨x,hx,rfl⟩ := hz
    exact ⟨-x,by rw [← sym]; exact neg_mem_neg.mpr hx,map_neg e x⟩
  intro x
  constructor
  · intro hx
    have m := neg _ hx
    change (-x,- -(1:ℝ)) ∈ e '' S at m
    rw [neg_neg] at m
    simpa only [abs_neg] using (f.top (-x)).mp m
  intro hx
  have m := neg _ ((f.top (-x)).mpr (by rwa [abs_neg]))
  change (- -x,-(1:ℝ)) ∈ e '' S at m
  rwa [neg_neg] at m

private theorem edge_chart (f : SideFrame S e u v) (body : Body S) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (n : ℕ) (w z : ℂ),
      exponentialTransform S (coord u v n w z) =
        c * Fibre.Z (e '' S) (Edge.horizontal w) (Edge.verticalFreq n z) := by
  let : (volume : Measure P).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨c,nc,lin⟩ := Fibre.linear_laplace e
  refine ⟨c,nc,fun n w z => ?_⟩
  let t : P →L[ℝ] ℂ :=
    (Edge.horizontal w).coprod ((Edge.verticalFreq n z) • Complex.ofRealCLM)
  have eq : coord u v n w z = t.comp e.toContinuousLinearMap := by
    ext1 x
    change (w / (π:ℂ)) * ((π:ℂ) * Complex.I * (⟪u,x⟫:ℂ)) +
      (((n:ℂ) * (π:ℂ) + z) / (π:ℂ)) * ((π:ℂ) * Complex.I * (⟪v,x⟫:ℂ)) =
        w * Complex.I * ((e x).1:ℂ) + Edge.verticalFreq n z * ((e x).2:ℂ)
    rw [f.first,f.second,Edge.verticalFreq]
    have nz : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  rw [eq,lin body.compact]
  rfl

theorem SideFrame.side_limit (f : SideFrame S e u v) (body : Body S) (sym : -S = S) :
    ∃ s : ℕ → ℂ, SideLimit S u v s := by
  obtain ⟨c,nc,chart⟩ := edge_chart f body
  let s := fun n => Edge.normalizer n / c
  have k := body.compact.image e.continuous
  have cv : Convex ℝ (e '' S) := body.convex.linear_image e.toLinearEquiv.toLinearMap
  have joint (p : ℂ × ℂ) :
      Tendsto (fun i : Edge.Input => rescale u v s (exponentialTransform S) i.1 i.2.1 i.2.2)
        (Edge.near p) (𝓝 (sinc p.1 * Complex.sin p.2)) := by
    refine (Edge.chart_limit k cv f.bound f.top (lower_side f sym) p).congr fun i => ?_
    rw [rescale,chart]
    unfold s
    rw [← mul_assoc,div_mul_cancel₀ _ nc]
  have cs : Continuous sinc := continuous_iff_continuousAt.mpr fun w =>
    ((Complex.differentiable_sin.analyticAt w).dslope 0).continuousAt
  have ct : Continuous (fun p : ℂ × ℂ => sinc p.1 * Complex.sin p.2) :=
    (cs.comp continuous_fst).mul (Complex.continuous_sin.comp continuous_snd)
  refine ⟨s,?_⟩
  unfold SideLimit
  apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
  intro p
  have test : Tendsto (fun i : Edge.Input => sinc i.2.1 * Complex.sin i.2.2)
      (Edge.near p) (𝓝 (sinc p.1 * Complex.sin p.2)) :=
    ct.continuousAt.tendsto.comp tendsto_snd
  exact (test.prodMk_nhds (joint p)).mono_right (nhds_le_uniformity _)

end Matheron.DoubleTilt.Turn
