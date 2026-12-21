import CommonGerm
import ContactLaw

/-! A finite sign certificate on an analytic family rules out even
countably many boundary laws covering that family. -/
open Set MeasureTheory Filter TauCeti Matheron.Liu
open scoped Topology
noncomputable section
namespace Matheron.Boundary
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {T : Set E} {u : ℝ → E →L[ℝ] ℂ}
local notation "V" => E →L[ℝ] ℂ

theorem law_entire [CompactSpace ↥(frontier T)] (μ : Measure ↥(frontier T)) [IsFiniteMeasure μ] :
    AnalyticOnNhd ℂ (fun w : V => ∫ p : ↥(frontier T), Complex.exp (w p) ∂μ) univ := by
  let : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  let F (v : V) (x : ↥(frontier T)) := Complex.exp (v x)
  have hc : Continuous (Function.uncurry F) :=
    Complex.continuous_exp.comp (continuous_fst.clm_apply
      (continuous_subtype_val.comp continuous_snd))
  have diff (x : ↥(frontier T)) (v : V) : HasFDerivAt (fun w => F w x)
      (F v x • evalDual (x : E)) v := (evalDual (x : E)).hasFDerivAt.cexp
  have ev : Continuous (evalDual (E := E)) :=
    (continuous_clm_apply (f := evalDual (E := E))).2 fun v => v.continuous
  have dc : Continuous (fun p : V × ↥(frontier T) => fderiv ℂ (fun w => F w p.2) p.1) := by
    simp_rw [(diff _ _).fderiv]
    exact hc.smul (ev.comp (continuous_subtype_val.comp continuous_snd))
  apply DifferentiableOn.analyticOnNhd_of_finiteDimensional _ isOpen_univ
  intro v _
  have d := hasFDerivAt_integral_of_continuousOn_fderiv (F := F) (𝕜 := ℂ) (μ := μ)
    (univ_mem : univ ∈ 𝓝 v) isCompact_univ MeasurableSet.univ
    (measure_lt_top μ univ).ne (Subset.refl _) hc.continuousOn
    (fun x _ y _ => (diff x y).differentiableAt.differentiableWithinAt) dc.continuousOn
  simpa only [Measure.restrict_univ] using d.differentiableAt.differentiableWithinAt
    (s := (univ : Set V))

def SignTest (T : Set E) (u : ℝ → V) : Prop :=
  ∃ (s : Finset ℝ) (c : ℝ → ℝ), ∀ p ∈ frontier T,
    (∑ t ∈ s, c t * (Complex.exp (u t p)).re) < 0

theorem SignTest.discrete (sign : SignTest T u) (kt : IsCompact T)
    (an : AnalyticOnNhd ℝ u univ) (μ : Measure ↥(frontier T)) [IsProbabilityMeasure μ] :
    {t | (∫ p : ↥(frontier T), Complex.exp (u t p) ∂μ) = 0}ᶜ ∈ Filter.codiscrete ℝ := by
  let : CompactSpace ↥(frontier T) :=
    isCompact_iff_compactSpace.mp (kt.of_isClosed_subset isClosed_frontier kt.isClosed.frontier_subset)
  let F (t : ℝ) (p : ↥(frontier T)) := Complex.exp (u t p)
  have ana : AnalyticOnNhd ℝ (fun t => ∫ p, F t p ∂μ) univ :=
    fun t ht => ((law_entire μ _ (mem_univ _)).restrictScalars (𝕜 := ℝ)).comp (an t ht)
  rcases ana.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with zero | disc
  · obtain ⟨s,c,neg⟩ := sign
    have int (t) : Integrable (F t) μ :=
      ((u t).continuous.comp continuous_subtype_val).cexp.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    let g (t : ℝ) (p : ↥(frontier T)) := c t * (F t p).re
    have ig (t) : Integrable (g t) μ := (int t).re.const_mul _
    let f (p : ↥(frontier T)) := -(∑ t ∈ s, g t p)
    have pos (p : ↥(frontier T)) : 0 < f p := neg_pos.mpr (neg p p.property)
    have i : Integrable f μ := (integrable_finsetSum s fun t _ => ig t).neg
    have hp : 0 < ∫ p, f p ∂μ := by
      apply (integral_pos_iff_support_of_nonneg (fun p => (pos p).le) i).mpr
      have full : Function.support f = univ := eq_univ_of_forall fun p => (pos p).ne'
      rw [full,measure_univ]
      exact zero_lt_one
    have eq (t) : (∫ p, g t p ∂μ) = 0 := by
      have rz : (∫ p, (F t p).re ∂μ) = 0 :=
        (integral_re (int t)).trans (congrArg Complex.re (show (∫ p, F t p ∂μ) = 0 from
          zero (mem_univ t)))
      unfold g
      rw [integral_const_mul,rz,mul_zero]
    unfold f at hp
    rw [integral_neg,integral_finsetSum s (fun t _ => ig t)] at hp
    simp [eq] at hp
  · exact disc

theorem SignTest.countable (sign : SignTest T u) (kt : IsCompact T)
    (an : AnalyticOnNhd ℝ u univ) (μ : Measure ↥(frontier T)) [IsProbabilityMeasure μ] :
    {t | (∫ p : ↥(frontier T), Complex.exp (u t p) ∂μ) = 0}.Countable := by
  exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    (compl_mem_codiscrete_iff.mp (sign.discrete kt an μ)).2

/-- In particular, take a closed interval of length 2π in an angular
parametrization. The exceptional set there is finite. -/
theorem SignTest.finite (sign : SignTest T u) (kt : IsCompact T)
    (an : AnalyticOnNhd ℝ u univ) (μ : Measure ↥(frontier T)) [IsProbabilityMeasure μ]
    {I : Set ℝ} (ki : IsCompact I) :
    {t ∈ I | (∫ p : ↥(frontier T), Complex.exp (u t p) ∂μ) = 0}.Finite := by
  have fin := ki.finite_sdiff_of_mem_codiscreteWithin
    (codiscreteWithin_mono (subset_univ _) (sign.discrete kt an μ))
  exact fin.subset fun _ ht => ⟨ht.1,fun h => h ht.2⟩

theorem SignTest.uncovered (sign : SignTest T u) (kt : IsCompact T)
    (an : AnalyticOnNhd ℝ u univ) {ι : Type} [Countable ι]
    (μ : ι → Measure ↥(frontier T)) (prob : ∀ i, IsProbabilityMeasure (μ i)) :
    ∃ t, ∀ i, (∫ p : ↥(frontier T), Complex.exp (u t p) ∂μ i) ≠ 0 := by
  by_contra! h
  apply not_countable_univ (α := ℝ)
  have inst (i : ι) : IsProbabilityMeasure (μ i) := prob i
  refine (countable_iUnion (fun i => sign.countable kt an (μ i))).mono ?_
  intro t _
  obtain ⟨i,hi⟩ := h t
  exact mem_iUnion.mpr ⟨i,hi⟩

end Matheron.Boundary
