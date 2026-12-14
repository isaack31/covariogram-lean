import ScaleMeans
import HarmonicComparison
import Mathlib.Analysis.Complex.Harmonic.MeanValue

open Filter Set Metric InnerProductSpace TauCeti
open scoped Topology
noncomputable section
namespace Matheron.Liu

/-- Truncating below at −t makes the scaled log continuous across zeros.
This cutoff eventually lies below every fixed finite growth rate. -/
def cutLog (t : ℝ) (z : ℂ) : ℝ :=
  t⁻¹ * Real.log (max ‖z‖ (Real.exp (-(t^2))))

private def Supported (u : ℂ → ℝ) : Prop :=
  Continuous u ∧ ∀ z, ∃ h : ℂ → ℝ, HarmonicAt h z ∧ u z = h z ∧ ∀ᶠ w in 𝓝 z, h w ≤ u w

private theorem Supported.add {u v : ℂ → ℝ} (p : Supported u) (q : Supported v) :
    Supported (u + v) := by
  refine ⟨p.1.add q.1,fun z => ?_⟩
  obtain ⟨f,hf,ef,bf⟩ := p.2 z
  obtain ⟨g,hg,eg,bg⟩ := q.2 z
  refine ⟨f+g,hf.add hg,congrArg₂ (·+·) ef eg,?_⟩
  filter_upwards [bf,bg] with x hx hy
  exact add_le_add hx hy

private theorem Supported.scale {u : ℂ → ℝ} (p : Supported u) {c : ℝ} (hc : 0 ≤ c) :
    Supported (c • u) := by
  refine ⟨continuous_const.smul p.1,fun z => ?_⟩
  obtain ⟨f,hf,ef,bf⟩ := p.2 z
  refine ⟨c • f,hf.const_smul,congrArg (c * ·) ef,?_⟩
  filter_upwards [bf] with x hx
  exact mul_le_mul_of_nonneg_left hx hc

private theorem cut_supported {t : ℝ} (ht : 0 < t) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f univ) : Supported (fun w => cutLog t (f w)) := by
  apply Supported.scale (c := t⁻¹) _ (inv_nonneg.mpr ht.le)
  let m := Real.exp (-(t^2))
  have hm : 0 < m := Real.exp_pos _
  have cf := continuousOn_univ.mp hf.continuousOn
  refine ⟨(cf.norm.max continuous_const).log (fun _ => (hm.trans_le (le_max_right _ _)).ne'),
    fun z => ?_⟩
  rcases le_total ‖f z‖ m with le|gt
  · refine ⟨_,harmonicAt_const (Real.log m),congrArg Real.log (max_eq_right le),?_⟩
    exact Eventually.of_forall fun _ => Real.log_le_log hm (le_max_right _ _)
  · have nz := hm.trans_le gt
    refine ⟨_,(hf z trivial).harmonicAt_log_norm (norm_pos_iff.mp nz),
      congrArg Real.log (max_eq_left gt),?_⟩
    filter_upwards [cf.norm.continuousAt.eventually (lt_mem_nhds nz)] with w hw
    exact Real.log_le_log hw (le_max_left _ _)

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]

def logMean (s : Scales) (f : W → ℂ) (v : W) : ℝ :=
  s.avg fun t => cutLog t (f ((t : ℂ) • v))

private theorem log_supported (s : Scales) {f : W → ℂ} (hf : AnalyticOnNhd ℂ f univ)
    {d : ℂ → W} (hd : AnalyticOnNhd ℂ d univ) : Supported (fun w => logMean s f (d w)) := by
  let u (i : ℕ) (w : ℂ) := cutLog (s.t i) (f ((s.t i : ℂ) • d w))
  have term (i : ℕ) : Supported (u i) := by
    refine cut_supported (s.pos i) ?_
    intro z hz
    exact (hf _ trivial).comp (analyticAt_const.smul (hd z hz))
  have all (r : Finset ℕ) : Supported (∑ i ∈ r, u i) := by
    induction r using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact ⟨continuous_const,fun _ => ⟨_,harmonicAt_const 0,rfl,Eventually.of_forall fun _ => le_rfl⟩⟩
    | @insert i r hi ih =>
      rw [Finset.sum_insert hi]
      exact (term i).add ih
  have a := (all (Finset.range s.len)).scale (c := (s.len:ℝ)⁻¹) (by positivity)
  convert a using 1
  ext w
  simp only [u,logMean,Scales.avg,Pi.smul_apply,Finset.sum_apply]

theorem logMean_majorant (s : Scales) {f : W → ℂ} (hf : AnalyticOnNhd ℂ f univ)
    {d : ℂ → W} (hd : AnalyticOnNhd ℂ d univ) (c : ℂ) (r : ℝ) :
    ∃ H, HarmonicOnNhd H (ball c r) ∧ ContinuousOn H (closedBall c r) ∧
      EqOn H (fun w => logMean s f (d w)) (sphere c r) ∧
      ∀ w ∈ closedBall c r, logMean s f (d w) ≤ H w := by
  have p := log_supported s hf hd
  obtain ⟨H,h,cont,eq⟩ :=
    exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
      (p.1.continuousOn (s := sphere c r))
  exact ⟨H,h,cont,eq,(subharmonic_of_support p.1 p.2 _).le_of_le_sphere
    p.1.continuousOn h cont (fun _ hx => (eq hx).ge)⟩

theorem logMean_disk (s : Scales) {f : W → ℂ} (hf : AnalyticOnNhd ℂ f univ)
    {d : ℂ → W} (hd : AnalyticOnNhd ℂ d univ) :
    Continuous (fun w => logMean s f (d w)) ∧
    logMean s f (d 0) ≤ Real.circleAverage (fun w => logMean s f (d w)) 0 1 := by
  obtain ⟨H,hh,hc,eq,le⟩ := logMean_majorant s hf hd 0 1
  have h : HarmonicContOnCl H (ball 0 |(1 : ℝ)|) := by
    rw [abs_one]
    exact ⟨hh,by rw [closure_ball _ one_ne_zero]; exact hc⟩
  refine ⟨(log_supported s hf hd).1, (le _ (mem_closedBall_self zero_le_one)).trans_eq ?_⟩
  rw [← h.circleAverage_eq]
  exact Real.circleAverage_congr_sphere (by simpa using eq)

end Matheron.Liu
