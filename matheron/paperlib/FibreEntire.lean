import FibreIntegral
import CommonGerm

open MeasureTheory Set Filter
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Fibre

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasureSpace X] [BorelSpace X]
    {A : Set (X × ℝ)}

theorem entire [IsFiniteMeasureOnCompacts (volume : Measure X)]
    (ha : IsCompact A) (f : X →L[ℝ] ℂ) : AnalyticOnNhd ℂ (Z A f) univ := by
  let F (t : ℂ) (p : X × ℝ) := Complex.exp (f p.1 + t*p.2)
  have hc : Continuous (Function.uncurry F) := by unfold Function.uncurry F; fun_prop
  have diff (p : X × ℝ) (t : ℂ) :
      HasDerivAt (fun u => F u p) (F t p * p.2) t := by
    simpa [F] using (((hasDerivAt_id' t).mul_const (p.2 : ℂ)).const_add (f p.1)).cexp
  have dc : Continuous (fun p : ℂ × (X × ℝ) => fderiv ℂ (fun u => F u p.2) p.1) := by
    simp_rw [(diff _ _).hasFDerivAt.fderiv]
    apply (continuous_clm_apply (f := fun p : ℂ × (X × ℝ) =>
      ContinuousLinearMap.toSpanSingleton ℂ (F p.1 p.2 * p.2.2))).2
    intro w
    change Continuous (fun p : ℂ × (X × ℝ) => w • (F p.1 p.2 * p.2.2))
    unfold F
    fun_prop
  apply DifferentiableOn.analyticOnNhd_of_finiteDimensional _ isOpen_univ
  intro t _
  exact (hasFDerivAt_integral_of_continuousOn_fderiv (F := F) (𝕜 := ℂ) (μ := volume)
    (univ_mem : univ ∈ 𝓝 t) ha ha.measurableSet ha.measure_lt_top.ne (Subset.refl _)
    hc.continuousOn (fun p _ u _ => (diff p u).differentiableAt.differentiableWithinAt)
    dc.continuousOn).differentiableAt.differentiableWithinAt

theorem reflected [FiniteDimensional ℝ X] [(volume : Measure X).IsAddHaarMeasure]
    (ha : IsCompact A) (f : X →L[ℝ] ℂ) (t : ℂ) : Z (-A) f t = Z A (-f) (-t) := by
  let : (volume : Measure (X × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  rw [Z,Z,← integral_indicator ha.neg.measurableSet,← integral_indicator ha.measurableSet,
    ← integral_neg_eq_self (A.indicator _) volume]
  apply integral_congr_ae
  filter_upwards with p
  by_cases hp : -p ∈ A <;> simp [hp]

/-- The exponential product determining the covariogram. -/
def spectrum (A : Set (X × ℝ)) (f : X →L[ℝ] ℂ) (t : ℂ) :=
  Z A f t * Z A (-f) (-t)

/-- The determinant comparing a body with its unit extrusion. -/
def det (A : Set (X × ℝ)) (f : X →L[ℝ] ℂ) (t : ℂ) :=
  Z (grow A) f t * Z A (-f) (-t) - Z A f t * Z (grow A) (-f) (-t)

variable [IsFiniteMeasureOnCompacts (volume : Measure X)]

theorem entire_spectrum (ha : IsCompact A) (f : X →L[ℝ] ℂ) :
    AnalyticOnNhd ℂ (spectrum A f) univ := by
  intro t _
  exact (entire ha f t trivial).mul ((entire ha (-f) (-t) trivial).comp
    (show AnalyticAt ℂ (fun u => -u) t from analyticAt_id.neg))

theorem entire_det (ha : IsCompact A) (f : X →L[ℝ] ℂ) :
    AnalyticOnNhd ℂ (det A f) univ := by
  intro t _
  have hn : AnalyticAt ℂ (fun u => -u) t := analyticAt_id.neg
  have hc := grow_compact ha
  exact ((entire hc f t trivial).mul ((entire ha (-f) (-t) trivial).comp hn)).sub
    ((entire ha f t trivial).mul ((entire hc (-f) (-t) trivial).comp hn))

end Matheron.Fibre
