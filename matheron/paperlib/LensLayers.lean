import LensBasic

open Set Filter MeasureTheory
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

variable {D S : Set Base} {r : Base → ℝ}

variable {m M : ℝ} {o : Base}

/-- Every intermediate superlevel is a strict, positive contraction of
the base about one fixed point. Nothing is assumed at the top level. -/
def ContractingLevels (D : Set Base) (r : Base → ℝ) (o : Base) : Prop :=
  ∃ m M : ℝ, (∀ x ∈ D, r x ∈ Icc m M) ∧
    ∀ t ∈ Ioo m M, ∃ a ∈ Ioo (0:ℝ) 1,
      {x ∈ D | t ≤ r x} = (fun x => o + a • (x-o)) '' D

/-- Integrate a signed test in the region below the graph. The selected
scale on each slice need not be a measurable function of the level. -/
theorem layers_pos (k : IsCompact D) (c : ContinuousOn r D)
    (bounds : ∀ x ∈ D, r x ∈ Icc m M) (lt : m < M)
    {w : Base → ℝ} (cw : Continuous w)
    (pos : ∀ t ∈ Ioo m M, 0 < ∫ x in {x ∈ D | t ≤ r x}, w x) :
    0 < ∫ x in D, (r x-m)*w x := by
  let T := (Icc m M ×ˢ D) ∩ (fun p : ℝ × Base => p.1-r p.2) ⁻¹' Iic 0
  have ct : IsCompact T := (isCompact_Icc.prod k).inter_preimage
    (continuous_fst.continuousOn.sub
      (c.comp continuous_snd.continuousOn (fun _ hx => hx.2))) isClosed_Iic
  let F (t : ℝ) (x : Base) := T.indicator (fun p => w p.2) (t,x)
  have i : Integrable (Function.uncurry F) ((volume.restrict (Ioo m M)).prod (volume.restrict D)) := by
    rw [Measure.prod_restrict]
    exact (((cw.comp continuous_snd).continuousOn.integrableOn_compact
      (μ := volume.prod volume) ct).integrable_indicator ct.measurableSet).integrableOn
  have left (t) (ht : t ∈ Ioo m M) : 0 < ∫ x in D, F t x := by
    have e : F t = {x ∈ D | t ≤ r x}.indicator w := by
      funext x
      have u : (t,x) ∈ T ↔ x ∈ D ∧ t ≤ r x := by
        change ((t ∈ Icc m M ∧ x ∈ D) ∧ t-r x ≤ 0) ↔ _
        simp [ht.1.le,ht.2.le]
      by_cases hw : x ∈ {x ∈ D | t ≤ r x}
      · exact (indicator_of_mem (u.mpr hw) _).trans (indicator_of_mem hw _).symm
      · exact (indicator_of_notMem (mt u.mp hw) _).trans (indicator_of_notMem hw _).symm
    have me : MeasurableSet {x ∈ D | t ≤ r x} :=
      (k.inter_preimage c isClosed_Ici).measurableSet
    rw [e,setIntegral_indicator me,inter_eq_self_of_subset_right (show {x ∈ D | t ≤ r x} ⊆ D from fun _ h => h.1)]
    exact pos t ht
  have right (x) (hx : x ∈ D) : (∫ t in Ioo m M, F t x) = (r x-m)*w x := by
    rw [← integral_Ioc_eq_integral_Ioo]
    have e : (∫ t in Ioc m M, F t x) =
        ∫ t in Ioc m M, (Iic (r x)).indicator (fun _ => w x) t := by
      refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
      have u : (t,x) ∈ T ↔ t ≤ r x := by
        change ((t ∈ Icc m M ∧ x ∈ D) ∧ t-r x ≤ 0) ↔ _
        simp [ht.1.le,ht.2,hx]
      simp only [F,indicator,u,mem_Iic]
    rw [e,setIntegral_indicator measurableSet_Iic,Ioc_inter_Iic,inf_eq_right.mpr (bounds x hx).2,
      setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr (bounds x hx).1),smul_eq_mul]
  rw [← setIntegral_congr_fun k.measurableSet right,← integral_integral_swap i]
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioo (fun t ht => (left t ht).le)) i.integral_prod_left).mpr
  exact lt_of_lt_of_le (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr lt))
    (measure_mono (fun t ht => ⟨(left t ht).ne',ht⟩))

theorem contracting_integral_pos (k : IsCompact D) {a : ℝ} (ha : 0 < a) {w : Base → ℝ}
    (h : 0 < ∫ x in D, w (o + a • (x-o))) :
    0 < ∫ x in (fun x => o + a • (x-o)) '' D, w x := by
  let : (volume : Measure Base).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let b := o-a • o
  have e : (fun x => o + a • (x-o)) '' D = (fun z => b+z) '' (a • D) := by
    change _ = (fun z => b+z) '' ((fun x => a • x) '' D)
    rw [image_image]
    simp only [b,smul_sub,sub_add_eq_add_sub,add_sub_assoc]
  have tr : (∫ x in (fun z => b+z) '' (a • D), w x) = ∫ z in a • D, w (b+z) := by
    have me : MeasurableSet ((fun z => b+z) '' (a • D)) :=
      ((k.smul a).image (continuous_const.add continuous_id)).measurableSet
    rw [← integral_indicator me,
        ← integral_add_left_eq_self (μ := volume) _ b,← integral_indicator (k.smul a).measurableSet]
    apply integral_congr_ae
    filter_upwards with z
    have j : b+z ∈ (fun v => b+v) '' (a • D) ↔ z ∈ a • D := by simp
    by_cases hz : z ∈ a • D
    · rw [indicator_of_mem (j.mpr hz),indicator_of_mem hz]
    · rw [indicator_of_notMem (mt j.mp hz),indicator_of_notMem hz]
  rw [e,tr]
  have g := Measure.setIntegral_comp_smul_of_pos volume (fun z => w (b+z)) D ha
  have p : 0 < ∫ x in D, w (b+a • x) := by
    simpa only [b,smul_sub,sub_add_eq_add_sub,add_sub_assoc] using h
  rw [g,smul_eq_mul] at p
  exact pos_of_mul_pos_right p (by positivity)

end Matheron.Fibre.Modes.Horizontal
