import WallExit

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

theorem cutoff_meas : Measurable (cutoff p C) :=
  (Mean.support_continuous C).measurable.indicator (closed_horizontal p).measurableSet

def band := {z : S × ℝ | z.2 < cutoff p C (B.dir z.1)}

theorem band_meas : MeasurableSet (band B p C) := measurableSet_lt measurable_snd
  ((cutoff_meas p C).comp (B.measurable_dir.comp measurable_fst))

theorem exit_ae : ∀ᵐ z ∂B.depths, ∀ᶠ t : ℝ in 𝓝[>] 0,
    p (B.depthPoint t z) ∈ exits (p '' K) (p '' (C : Set V)) t ↔ z ∈ band B p C := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have diff : ∀ᵐ z ∂B.depths, z.2 ≠ cutoff p C (B.dir z.1) := by
    have m : Measurable (fun z : S × ℝ => cutoff p C (B.dir z.1)) :=
      (cutoff_meas p C).comp (B.measurable_dir.comp measurable_fst)
    apply (Measure.ae_prod_iff_ae_ae (μ := B.law) (ν := μ)
      (p := fun z => z.2 ≠ cutoff p C (B.dir z.1)) (measurableSet_eq_fun measurable_snd m).compl).mpr
    filter_upwards with u
    exact μ.ae_ne _
  have ps : ∀ᵐ z ∂B.depths, 0 < z.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  have up : QuasiMeasurePreserving Prod.fst B.depths B.law := Measure.quasiMeasurePreserving_fst
  filter_upwards [diff,ps,up.ae B.ray_normal,up.ae B.regular,up.ae B.contact] with z d hz b reg c
  apply limit_exit hK p C (B.inside z.1) (B.dir_unit z.1) b _ _ hz d
  · intro y hy
    rw [real_inner_comm (B.point z.1) (B.dir z.1)]
    exact (sub_nonneg.mp (depth_nonneg hK _ hy)).trans_eq c.symm
  · intro w hw h
    apply reg w hw
    intro y hy
    have k := depth_nonneg hK w hy
    unfold depth at k h
    linarith

theorem band_value (origin : 0 ∈ C) {f : V → ℝ} (m : Measurable f)
    {A : ℝ} (b : ∀ x ∈ K, ‖f x‖ ≤ A) :
    (∫ z in band B p C, f (B.point z.1) ∂B.depths) =
      ∫ u, f (B.point u) * cutoff p C (B.dir u) ∂B.law := by
  obtain ⟨R,r⟩ := (isCompact_sphere (0 : V) 1).exists_bound_of_continuousOn
    (Mean.support_continuous C).continuousOn
  have sub : band B p C ⊆ {z : S × ℝ | z.2 < max R 0} := by
    intro z hz
    refine lt_of_lt_of_le (show z.2 < cutoff p C (B.dir z.1) from hz) ?_
    by_cases h : B.dir z.1 ∈ horizontal p
    · rw [cutoff,indicator_of_mem h]
      exact (le_abs_self _).trans ((r _ (B.normal z.1).property).trans (le_max_left _ _))
    · rw [cutoff,indicator_of_notMem h]
      exact le_max_right _ _
  let : IsFiniteMeasure (B.depths.restrict (band B p C)) := by
    have le : B.depths.restrict (band B p C) ≤ B.depths.restrict {z : S × ℝ | z.2 < max R 0} :=
      Measure.restrict_mono sub le_rfl
    rw [B.depth_restrict] at le
    exact ⟨lt_of_le_of_lt (le univ) (measure_lt_top _ _)⟩
  have i : IntegrableOn (fun z : S × ℝ => f (B.point z.1)) (band B p C) B.depths :=
    Integrable.of_bound (m.comp (B.point.continuous.measurable.comp measurable_fst)).aestronglyMeasurable
      A (.of_forall fun z => b _ (B.inside z.1))
  rw [← integral_indicator (band_meas B p C),BoundaryFrame.depths,
    integral_prod _ (i.integrable_indicator (band_meas B p C))]
  apply integral_congr_ae
  filter_upwards with u
  have pos : 0 ≤ cutoff p C (B.dir u) := by
    have j := inner_le_innerSupportFun (B.dir u) origin
    rw [inner_zero_left] at j
    by_cases h : B.dir u ∈ horizontal p
    · rwa [cutoff,indicator_of_mem h]
    · rw [cutoff,indicator_of_notMem h]
  change (∫ s in Ioi (0 : ℝ), (Iio (cutoff p C (B.dir u))).indicator (fun _ => f (B.point u)) s) = _
  rw [setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,setIntegral_const,smul_eq_mul,
    Measure.real, Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal pos,mul_comm]

/-- At every small scale, a projected exit with nonzero radial weight
is confined to a single integrable strip, independent of the scale. -/
theorem strip :
    ∃ T : ℝ, ∀ᵐ z ∂B.depths, ∀ t : ℝ, 0 < t → B.weight t z ≠ 0 →
      p (B.depthPoint t z) ∈ exits (p '' K) (p '' (C : Set V)) t → z.2 < T := by
  obtain ⟨R,r⟩ := C.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨γ,hg,_,lower⟩ := B.depth_lower
  refine ⟨R/γ,?_⟩
  filter_upwards [lower] with z l
  intro t ht hw he
  obtain ⟨_,⟨w,hw',rfl⟩,out⟩ := he
  by_contra! h
  have mem : B.depthPoint t z + t • w ∈ K := by
    apply Windows.mem_of_unit hK
    intro u hu
    have m := l t⁻¹ (inv_pos.mpr ht) (by rwa [inv_inv]) u hu
    rw [inv_inv,← div_eq_inv_mul,le_div_iff₀ ht] at m
    have j := real_inner_le_norm u w
    rw [hu,one_mul] at j
    have y : ⟪u,w⟫ ≤ γ*z.2 :=
      (j.trans (r w hw')).trans (((div_le_iff₀ hg).mp h).trans_eq (mul_comm _ _))
    have d := (mul_le_mul_of_nonneg_right y ht.le).trans m
    unfold depth at d ⊢
    rw [inner_add_right,real_inner_smul_right]
    linarith
  exact out ⟨_,mem,by rw [map_add,map_smul]⟩

end Matheron.Wall
