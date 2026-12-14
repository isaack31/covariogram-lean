import WallBand

open Set Metric MeasureTheory Filter ConvexBody
open scoped Pointwise RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron.Wall
open Surface Caps
variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "S" => sphere (0 : V) 1
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {hK : Body K} (B : BoundaryFrame hK) (p : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] X) (C : ConvexBody (EuclideanSpace ℝ (Fin n)))

/-- The density need only have the correct inward radial limit. -/
structure Trace (f : V → ℝ) : Prop where
  meas : Measurable f
  bounded : ∃ A : ℝ, ∀ x ∈ K, ‖f x‖ ≤ A
  limit : ∀ z : S × ℝ, 0 < z.2 →
    Tendsto (fun t => f (B.depthPoint t z)) (𝓝[>] 0) (𝓝 (f (B.point z.1)))

theorem trace_one : Trace B (fun _ => 1) :=
  ⟨measurable_const,⟨1,fun _ _ => by simp⟩,fun _ _ => tendsto_const_nhds⟩

/-- Integrating a projected strip recovers precisely the part of the
surface integral carried by covectors annihilating the projection kernel. -/
theorem strip_limit (hn : 1 ≤ n) (origin : 0 ∈ C) {f : V → ℝ} (a : Trace B f) :
    Tendsto (fun t : ℝ => (∫ x in K,
      (exits (p '' K) (p '' (C : Set V)) t).indicator (fun _ => f x) (p x)) / t)
      (𝓝[>] 0) (𝓝 (∫ u, f (B.point u) * cutoff p C (B.dir u) ∂B.law)) := by
  let L (t : ℝ) := p ⁻¹' exits (p '' K) (p '' (C : Set V)) t
  have m (t) : MeasurableSet (L t) :=
    ((open_exits (hK.compact.image p.continuous_of_finiteDimensional).isClosed _ t).preimage
      p.continuous_of_finiteDimensional).measurableSet
  obtain ⟨A,b⟩ := a.bounded
  obtain ⟨T,off⟩ := strip B p C
  let U := {z : S × ℝ | z.2 < T}
  have mu : MeasurableSet U := measurableSet_lt measurable_snd measurable_const
  have pos : ∀ᵐ z ∂B.depths, 0 < z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  let G (t : ℝ) := B.sample t ((L t).indicator f)
  have bd : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ᵐ z ∂B.depths, ‖G t z‖ ≤ U.indicator (fun _ => |A|) z := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [pos,off] with z hz d
    have nonneg : 0 ≤ U.indicator (fun _ => |A|) z := indicator_nonneg (fun _ _ => abs_nonneg _) _
    by_cases hw : B.weight t z = 0
    · simpa only [G,BoundaryFrame.sample,hw,zero_mul,norm_zero] using nonneg
    by_cases he : B.depthPoint t z ∈ L t
    · have h : z ∈ U := d t ht hw he
      simp only [G,BoundaryFrame.sample,indicator_of_mem he,indicator_of_mem h,norm_mul,
        Real.norm_of_nonneg (B.weight_nonneg t z)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (B.weight_le_one ht hz)).trans
        ((b _ (B.depthPoint_mem ht hz hw)).trans (le_abs_self _))
    · simpa only [G,BoundaryFrame.sample,indicator_of_notMem he,mul_zero,norm_zero] using nonneg
  have i : Integrable (U.indicator (fun _ => |A|)) B.depths := by
    rw [integrable_indicator_iff mu,IntegrableOn]
    unfold U
    rw [B.depth_restrict]
    exact integrable_const _
  have conv : ∀ᵐ z ∂B.depths, Tendsto (fun t => G t z) (𝓝[>] 0)
      (𝓝 ((band B p C).indicator (fun z => f (B.point z.1)) z)) := by
    filter_upwards [pos,exit_ae B p C] with z hz ex
    by_cases h : z ∈ band B p C
    · rw [indicator_of_mem h]
      have w : Tendsto (fun t => B.weight t z) (𝓝[>] 0) (𝓝 1) := by
        simpa only [BoundaryFrame.sample,mul_one] using
          B.sample_limit (continuous_const (y := (1:ℝ))) z
      refine (show Tendsto (fun t => B.sample t f z) (𝓝[>] 0) (𝓝 (f (B.point z.1))) from
        by simpa only [BoundaryFrame.sample,one_mul] using w.mul (a.limit z hz)).congr' ?_
      filter_upwards [ex] with t ht
      simp only [G,BoundaryFrame.sample,indicator_of_mem (show B.depthPoint t z ∈ L t from ht.mpr h)]
    · rw [indicator_of_notMem h]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ex] with t ht
      simp only [G,BoundaryFrame.sample,indicator_of_notMem
        (show B.depthPoint t z ∉ L t from mt ht.mp h),mul_zero]
  rw [← band_value B p C origin a.meas b,← integral_indicator (band_meas B p C)]
  refine (tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun t =>
    (B.sample_meas t (a.meas.indicator (m t))).aestronglyMeasurable) bd i conv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change (∫ z, B.sample t ((L t).indicator f) z ∂B.depths) =
    (∫ x in K, (L t).indicator f x) / t
  rw [B.depth_integral hn ht (a.meas.indicator (m t)),mul_div_cancel_left₀ _ (ne_of_gt ht)]
  rfl

end Matheron.Wall
