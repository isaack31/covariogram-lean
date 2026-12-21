import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! Differentiation of two finite measures on the line, including singular
continuous measures. The variable in which we differentiate is cumulative
mass. Both open and closed lower cuts enter the same monotone envelope. -/
open Set MeasureTheory Filter Metric
open scoped ENNReal Topology
noncomputable section
namespace Matheron.Contact.Facet

variable (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private theorem diffuse_measurable : MeasurableSet {x : ℝ | μ {x} = 0} := by
  have count : Set.Countable {x : ℝ | 0 < μ {x}} :=
    Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ) (As := fun x => {x})
      measurableSet_singleton (fun _ _ h => Set.disjoint_singleton.mpr h)
  rw [show {x : ℝ | μ {x} = 0} = {x : ℝ | 0 < μ {x}}ᶜ by
    ext x
    simp only [mem_ofPred_eq,mem_compl_iff,not_lt,nonpos_iff_eq_zero]]
  exact count.measurableSet.compl

private theorem cut_eq {x : ℝ} (hx : μ {x} = 0) :
    μ.real (Iio x) = μ.real (Iic x) := by
  have e : Iic x \ Iio x = {x} := by
    ext t
    simp only [Set.mem_sdiff,mem_Iic,mem_Iio,not_lt,mem_singleton_iff,le_antisymm_iff]
  have h := measureReal_sdiff (μ := μ) (Iio_subset_Iic_self (a := x))
    measurableSet_Iio (measure_ne_top μ _)
  rw [e,show μ.real {x} = 0 by simp [measureReal_def,hx]] at h
  linarith

/-- In cumulative mass coordinates, the nonatomic part of a finite
measure is bounded by Lebesgue measure. Jumps leave gaps in the image. -/
theorem cdf_map_le_volume :
    (μ.restrict {x : ℝ | μ {x} = 0}).map (fun x => μ.real (Iic x)) ≤ volume := by
  let F (x : ℝ) := μ.real (Iic x)
  have mono : Monotone F := fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)
  have m := diffuse_measurable μ
  rw [← hausdorffMeasure_real]
  apply Measure.le_hausdorffMeasure 1 _ 1 zero_lt_one
  intro s _
  rw [ENNReal.rpow_one]
  refine (measure_mono (show s ⊆ closure s from subset_closure)).trans ?_
  have mc : MeasurableSet (F ⁻¹' closure s) := mono.measurable isClosed_closure.measurableSet
  rw [Measure.map_apply mono.measurable isClosed_closure.measurableSet,
    Measure.restrict_apply mc,(mc.inter m).measure_eq_iSup_isCompact μ]
  refine iSup_le fun K => iSup_le fun sub => iSup_le fun k => ?_
  rcases K.eq_empty_or_nonempty with rfl | ne
  · simp
  obtain ⟨u,hu,lo⟩ := k.exists_isMinOn ne (continuous_id : Continuous (id : ℝ → ℝ)).continuousOn
  obtain ⟨v,hv,hi⟩ := k.exists_isMaxOn ne (continuous_id : Continuous (id : ℝ → ℝ)).continuousOn
  have uv : u ≤ v := lo hv
  have d := Metric.edist_le_ediam_of_mem (show F v ∈ closure s from (sub hv).1)
    (show F u ∈ closure s from (sub hu).1)
  rw [edist_dist,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (mono uv)),
    Metric.ediam_closure] at d
  have mass : μ.real (Icc u v) = F v - F u := by
    have eq : Icc u v = Iic v \ Iio u := by
      ext t
      simp only [Set.mem_sdiff,mem_Iic,mem_Iio,mem_Icc,not_lt,and_comm]
    rw [eq,measureReal_sdiff (show Iio u ⊆ Iic v from
      fun _ ht => mem_Iic.mpr ((mem_Iio.mp ht).le.trans uv)) measurableSet_Iio (measure_ne_top μ _),
      cut_eq μ (show μ {u} = 0 from (sub hu).2)]
  refine (measure_mono (show K ⊆ Icc u v from fun _ hx => ⟨lo hx,hi hx⟩)).trans ?_
  rwa [← mass,ofReal_measureReal] at d

private def heights (t : ℝ) : Set ℝ :=
  insert 0 {z | ∃ A : Set ℝ, IsLowerSet A ∧ μ.real A ≤ t ∧ ν.real A = z}

private def envelope (t : ℝ) : ℝ := sSup (heights μ ν t)

omit [IsFiniteMeasure μ] in
private theorem heights_bdd (t : ℝ) : BddAbove (heights μ ν t) := by
  refine ⟨ν.real univ,?_⟩
  rintro _ (rfl | ⟨A,_,_,rfl⟩)
  · exact measureReal_nonneg
  exact measureReal_mono (subset_univ A)

omit [IsFiniteMeasure μ] in
private theorem envelope_mono : Monotone (envelope μ ν) := by
  intro r t h
  apply csSup_le (show (heights μ ν r).Nonempty from ⟨0,Or.inl rfl⟩)
  intro z hz
  apply le_csSup (heights_bdd μ ν t)
  rcases hz with h0 | ⟨A,ha,le,eq⟩
  · exact Or.inl h0
  exact Or.inr ⟨A,ha,le.trans h,eq⟩

private theorem envelope_below {A : Set ℝ} (ha : IsLowerSet A) {s : ℝ}
    (hs : s < μ.real A) : envelope μ ν s ≤ ν.real A := by
  apply csSup_le (show (heights μ ν s).Nonempty from ⟨0,Or.inl rfl⟩)
  rintro _ (rfl | ⟨B,hb,le,rfl⟩)
  · exact measureReal_nonneg
  exact measureReal_mono ((hb.total ha).resolve_right (fun sub =>
    hs.not_ge ((measureReal_mono (μ := μ) sub).trans le)))

/-- The value of either cut at mass t lies between the left limit of
the envelope and its value at t. Both have the same linear estimate. -/
private theorem cut_estimate {t a : ℝ} (der : HasDerivAt (envelope μ ν) a t)
    {ε : ℝ} (pe : 0 < ε) :
    ∃ δ > 0, ∀ A : Set ℝ, IsLowerSet A → |μ.real A - t| < δ →
      |ν.real A - envelope μ ν t - (μ.real A - t)*a| ≤ ε*|μ.real A - t| := by
  have ev : ∀ᶠ s in 𝓝 t,
      |envelope μ ν s - envelope μ ν t - (s-t)*a| ≤ ε*|s-t| := by
    simpa only [Real.norm_eq_abs,smul_eq_mul] using (hasDerivAt_iff_isLittleO.mp der).def pe
  obtain ⟨δ,pδ,good⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨δ,pδ,fun A ha hA => ?_⟩
  have inside : μ.real A ∈ ball t δ := by rwa [mem_ball,Real.dist_eq]
  have up : ν.real A ≤ envelope μ ν (μ.real A) :=
    le_csSup (heights_bdd μ ν _) (Or.inr ⟨A,ha,le_rfl,rfl⟩)
  let L (s : ℝ) := envelope μ ν t + (s-t)*a - ε*|s-t|
  have cont : Continuous L := by unfold L; fun_prop
  have low : L (μ.real A) ≤ ν.real A := by
    apply le_of_tendsto ((cont.tendsto (μ.real A)).mono_left
      (nhdsWithin_le_nhds (s := Iio (μ.real A))))
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds inside)] with s hs h
    refine le_trans ?_ (envelope_below μ ν ha (show s < μ.real A from hs))
    unfold L
    linarith only [(abs_le.mp (good (mem_ball.mp h))).1]
  unfold L at low
  exact abs_le.mpr ⟨by linarith only [low],by linarith only [up,(abs_le.mp (good (mem_ball.mp inside))).2]⟩

private theorem open_mass {u v : ℝ} (lt : u < v) :
    μ.real (Ioo u v) = μ.real (Iio v) - μ.real (Iic u) := by
  have eq : Ioo u v = Iio v \ Iic u := by
    ext t
    simp only [Set.mem_sdiff,mem_Iic,mem_Iio,mem_Ioo,not_le,and_comm]
  rw [eq,measureReal_sdiff (show Iic u ⊆ Iio v from fun _ ht => mem_Iio.mpr ((mem_Iic.mp ht).trans_lt lt))
    measurableSet_Iic (measure_ne_top μ _)]

/-- The estimate is uniform over all small open intervals with x in
their closure, including ones whose two endpoints vary independently. -/
theorem ae_open_ratio_mass :
    ∀ᵐ x ∂μ, μ {x} = 0 → ∃ a : ℝ, 0 ≤ a ∧ ∀ ε : ℝ, 0 < ε → ∃ δ > 0,
      ∀ u v : ℝ, u ≤ x → x ≤ v → μ.real (Ioo u v) < δ →
        |ν.real (Ioo u v) - a * μ.real (Ioo u v)| ≤ ε * μ.real (Ioo u v) := by
  have mono : Monotone (fun x => μ.real (Iic x)) :=
    fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)
  have hd : ∀ᵐ x ∂μ.restrict {x : ℝ | μ {x} = 0},
      DifferentiableAt ℝ (envelope μ ν) (μ.real (Iic x)) :=
    ae_of_ae_map mono.measurable.aemeasurable
      ((envelope_mono μ ν).ae_differentiableAt.filter_mono (ae_mono (cdf_map_le_volume μ)))
  filter_upwards [(ae_restrict_iff' (diffuse_measurable μ)).mp hd] with x hx
  intro zero
  have der := (hx zero).hasDerivAt
  refine ⟨_,der.nonneg_of_monotone (envelope_mono μ ν),fun ε pe => ?_⟩
  obtain ⟨δ,pδ,est⟩ := cut_estimate μ ν der pe
  refine ⟨δ,pδ,fun u v hu hv small => ?_⟩
  rcases (hu.trans hv).eq_or_lt with rfl | lt
  · simp
  rw [open_mass μ lt] at small
  have left : μ.real (Iic u) ≤ μ.real (Iic x) := mono hu
  have right : μ.real (Iic x) ≤ μ.real (Iio v) := by
    rw [← cut_eq μ zero]
    exact measureReal_mono (Iio_subset_Iio hv)
  have ln := sub_nonpos.mpr left
  have rp := sub_nonneg.mpr right
  have h₁ := est (Iic u) (IsLowerSet.Iic _) (by
    rw [abs_of_nonpos ln]; linarith only [small,right])
  have h₂ := est (Iio v) (IsLowerSet.Iio _) (by
    rw [abs_of_nonneg rp]; linarith only [small,left])
  rw [abs_le,abs_of_nonpos ln] at h₁
  rw [abs_le,abs_of_nonneg rp] at h₂
  rw [open_mass ν lt,open_mass μ lt,abs_le]
  exact ⟨by linarith only [h₁.2,h₂.1],by linarith only [h₁.1,h₂.2]⟩

/-- The two one-sided estimates use the same coefficient. -/
theorem ae_open_ratio :
    ∀ᵐ x ∂μ, μ {x} = 0 → ν {x} = 0 → ∃ a : ℝ, 0 ≤ a ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ y in 𝓝 x,
        |ν.real (Ioo x y) - a * μ.real (Ioo x y)| ≤ ε * μ.real (Ioo x y) ∧
        |ν.real (Ioo y x) - a * μ.real (Ioo y x)| ≤ ε * μ.real (Ioo y x) := by
  filter_upwards [ae_open_ratio_mass μ ν] with x hx
  intro zero _
  obtain ⟨a,pa,good⟩ := hx zero
  refine ⟨a,pa,fun ε pe => ?_⟩
  obtain ⟨δ,pδ,est⟩ := good ε pe
  obtain ⟨U,sub,op,small⟩ := Set.exists_isOpen_lt_of_lt (μ := μ) {x} (ENNReal.ofReal δ)
    (by rw [zero]; exact ENNReal.ofReal_pos.mpr pδ)
  obtain ⟨r,pr,inc⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds (sub (mem_singleton x)))
  have m : μ.real U < δ := by
    have h := (ENNReal.toReal_lt_toReal (measure_ne_top μ U) ENNReal.ofReal_ne_top).mpr small
    rwa [ENNReal.toReal_ofReal pδ.le] at h
  have inside (u v : ℝ) (hu : u ∈ ball x r) (hv : v ∈ ball x r) :
      μ.real (Ioo u v) < δ := by
    refine (measureReal_mono (μ := μ) (show Ioo u v ⊆ U from ?_)).trans_lt m
    intro z hz
    apply inc
    rw [mem_ball,Real.dist_eq,abs_lt] at hu hv ⊢
    exact ⟨by linarith only [hu.1,hz.1],by linarith only [hv.2,hz.2]⟩
  filter_upwards [ball_mem_nhds x pr] with y hy
  rcases le_total x y with h | h
  · exact ⟨est x y le_rfl h (inside x y (mem_ball_self pr) hy),
      by simp [Ioo_eq_empty_of_le h]⟩
  exact ⟨by simp [Ioo_eq_empty_of_le h],est y x h le_rfl (inside y x hy (mem_ball_self pr))⟩

end Matheron.Contact.Facet
