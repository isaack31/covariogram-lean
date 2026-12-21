import LiftedVolume

/-! Turn a nonnegative concave weight on a six-dimensional body into
ordinary slice volumes by adding one coordinate. -/
open Set MeasureTheory Real
noncomputable section
namespace Matheron.Contact.Tangential

abbrev Chart := ℝ × Five

def section5 (K : Set Chart) (x : ℝ) := {y : Five | (x,y) ∈ K}

def under (K : Set Chart) (g : Chart → ℝ) : Set (ℝ × SliceSpace) :=
  {z | (z.1,(view z.2).1) ∈ K ∧ (view z.2).2 ∈ Icc 0 (g (z.1,(view z.2).1))}

variable {K : Set Chart} {g : Chart → ℝ} {x : ℝ}

private def wrap (p : Chart × ℝ) : ℝ × SliceSpace := (p.1.1,view.symm (p.1.2,p.2))

theorem compact_under (k : IsCompact K) (cg : Continuous g) : IsCompact (under K g) := by
  obtain ⟨B,hB⟩ := k.exists_bound_of_continuousOn cg.continuousOn
  let T := {p : Chart × ℝ | p.2 ≤ g p.1}
  have eq : under K g = wrap '' ((K ×ˢ Icc 0 B) ∩ T) := by
    ext z
    constructor
    · intro hz
      have bd := (le_abs_self _).trans (hB _ hz.1)
      refine ⟨((z.1,(view z.2).1),(view z.2).2),⟨⟨hz.1,hz.2.1,hz.2.2.trans bd⟩,hz.2.2⟩,?_⟩
      simp only [wrap,Prod.mk.eta,ContinuousLinearEquiv.symm_apply_apply]
    rintro ⟨p,hp,rfl⟩
    simp only [under,mem_ofPred_eq,wrap,ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨hp.1.1,hp.1.2.1,hp.2⟩
  rw [eq]
  exact ((k.prod isCompact_Icc).inter_right
    (isClosed_le continuous_snd (cg.comp continuous_fst))).image
      (continuous_fst.fst.prodMk (view.symm.continuous.comp (continuous_fst.snd.prodMk continuous_snd)))

theorem convex_under (c : ConcaveOn ℝ K g) : Convex ℝ (under K g) := by
  intro x hx y hy a b ha hb e
  have h := c.2 hx.1 hy.1 ha hb e
  simp only [under,mem_ofPred_eq]
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,map_add,map_smul]
  exact ⟨c.1 hx.1 hy.1 ha hb e,add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1),
    (add_le_add (mul_le_mul_of_nonneg_left hx.2.2 ha)
      (mul_le_mul_of_nonneg_left hy.2.2 hb)).trans h⟩

theorem under_spans (pos : ∀ z ∈ K, 0 ≤ g z) (n : (section5 K x).Nonempty) :
    (level (under K g) x).Nonempty := by
  obtain ⟨v,hv⟩ := n
  exact ⟨view.symm (v,0),by
    simp only [level,under,mem_ofPred_eq,ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨hv,le_rfl,pos _ hv⟩⟩

theorem density_under (k : IsCompact K) (cg : Continuous g)
    (pos : ∀ z ∈ K, 0 ≤ g z) (x : ℝ) :
    density (under K g) x = ∫ y in section5 K x, g (x,y) := by
  let S := level (under K g) x
  let U := view.symm ⁻¹' S
  have ks : IsCompact S := compact_level (compact_under k cg) x
  have ku : IsCompact U := by
    have e : U = view '' S := by
      ext p
      constructor
      · exact fun hp => ⟨view.symm p,hp,view.apply_symm_apply _⟩
      rintro ⟨v,hv,rfl⟩
      change view.symm (view v) ∈ S
      rwa [view.symm_apply_apply]
    rw [e]
    exact ks.image view.continuous
  have pres := WithLp.volume_preserving_symm_measurableEquiv_toLp_prod Five ℝ
  have id : density (under K g) x = volume.real U := by
    rw [density,← integral_indicator_one ks.measurableSet,
      ← integral_indicator_one ku.measurableSet,← pres.integral_comp']
    apply integral_congr_ae
    filter_upwards with z
    change S.indicator 1 z = U.indicator (1 : Five × ℝ → ℝ) (view z)
    have e : view z ∈ U ↔ z ∈ S := by
      change view.symm (view z) ∈ S ↔ _
      rw [view.symm_apply_apply]
    by_cases h : z ∈ S
    · rw [indicator_of_mem h,indicator_of_mem (e.mpr h)]
      rfl
    rw [indicator_of_notMem h,indicator_of_notMem (mt e.mp h)]
  have int : Integrable (U.indicator (1 : Five × ℝ → ℝ))
      ((volume : Measure Five).prod volume) :=
    (integrable_indicator_iff ku.measurableSet).mpr (integrableOn_const ku.measure_lt_top.ne)
  have ms : MeasurableSet (section5 K x) :=
    k.measurableSet.preimage (measurable_const.prodMk measurable_id)
  rw [id,← integral_indicator_one ku.measurableSet,Measure.volume_eq_prod,
    integral_prod _ int,← integral_indicator ms]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : (x,y) ∈ K
  · have eq : (fun r : ℝ => U.indicator (1 : Five × ℝ → ℝ) (y,r)) =
        (Icc 0 (g (x,y))).indicator 1 := by
      ext1 r
      simp [U,S,level,under,indicator,hy]
    rw [eq,integral_indicator_one measurableSet_Icc,Real.volume_real_Icc_of_le (pos _ hy),
      sub_zero,indicator_of_mem (show y ∈ section5 K x from hy)]
  simp [U,S,level,under,section5,indicator,hy]

theorem compact_section5 (k : IsCompact K) (x : ℝ) : IsCompact (section5 K x) :=
  (k.image continuous_snd).of_isClosed_subset
    (k.isClosed.preimage (continuous_const.prodMk continuous_id)) fun w hw => ⟨(x,w),hw,rfl⟩

theorem density_under_le {M : ℝ} (k : IsCompact K) (cg : Continuous g)
    (nonneg : ∀ z ∈ K, 0 ≤ g z) (bd : ∀ z ∈ K, g z ≤ M) (x : ℝ) :
    density (under K g) x ≤ M * volume.real (section5 K x) := by
  rw [density_under k cg nonneg]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const (compact_section5 k x).measure_lt_top ?_
  intro y hy
  rw [Real.norm_eq_abs,abs_of_nonneg (nonneg (x,y) hy)]
  exact bd _ hy

end Matheron.Contact.Tangential
