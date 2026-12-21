import ChordRegions

/-! On bounded windows the only input on section weights is a mean
error. The wave and the tilt of the cutting plane may vary together. -/
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact.Tangential

abbrev Base := ℝ × ℝ
abbrev Density := Base → ℂ

def flat (S : Set Base) (c : ℂ) : Density := S.indicator (fun _ => c)

/-- The density is extended by zero off its projected body. -/
def TraceAt {ι : Type*} (l : Filter ι) (G : ι → Density) (S : ι → Set Base) (c : ℂ) : Prop :=
  ∀ M > 0, (∀ᶠ i in l, IntegrableOn (G i) (box M)) ∧
    Tendsto (fun i => ∫ z in box M, ‖G i z - flat (S i) c z‖) l (𝓝 0)

def sample (g : Density) (b t R M : ℝ) :=
  ∫ z in box M ∩ gate t R, wave b t z * g z

theorem flat_integrable {S : Set Base} (ms : MeasurableSet S) (c : ℂ) (M : ℝ) :
    IntegrableOn (flat S c) (box M) :=
  (integrableOn_const (compact_box M).measure_lt_top.ne).indicator ms

private theorem compare_flat {M : ℝ} {S T : Set Base} (ms : MeasurableSet S)
    (mt : MeasurableSet T) {g : Density} (ig : IntegrableOn g (box M)) (c : ℂ) :
    (∫ z in box M, ‖g z - flat T c z‖) ≤
      (∫ z in box M, ‖g z - flat S c z‖) + ‖c‖ * ∫ z in box M, mismatch S T z := by
  have i : IntegrableOn (mismatch S T) (box M) :=
    (integrableOn_const (C := (1:ℝ)) (compact_box M).measure_lt_top.ne).mono'
      (mismatch_measurable ms mt).aestronglyMeasurable (Eventually.of_forall (mismatch_bound _ _))
  have igs : IntegrableOn (fun z => ‖g z - flat S c z‖) (box M) :=
    (ig.sub (flat_integrable ms c M)).norm
  rw [← integral_const_mul,← integral_add igs (i.const_mul _)]
  apply integral_mono (ig.sub (flat_integrable mt c M)).norm
    (igs.add (i.const_mul _))
  intro z
  have eq : ‖flat S c z - flat T c z‖ = ‖c‖ * mismatch S T z := by
    by_cases hs : z ∈ S <;> by_cases ht : z ∈ T <;> simp [flat,mismatch,hs,ht]
  change ‖g z - flat T c z‖ ≤ ‖g z - flat S c z‖ + ‖c‖ * mismatch S T z
  rw [← eq,← dist_eq_norm,← dist_eq_norm,← dist_eq_norm]
  exact dist_triangle _ _ _

variable {ι : Type*} {l : Filter ι} {G : ι → Density} {S : ℕ → Set Base}
    {d : ChordSides} {c : ℂ} {b : ℝ}

theorem TraceAt.epigraph {j : ι → ℕ} (h : TraceAt l G (fun i => S (j i)) c)
    (hS : RegionLimit S d) (hj : Tendsto j l atTop) :
    TraceAt l G (fun _ => d.region) c := by
  intro M hM
  obtain ⟨int,lim⟩ := h M hM
  have up := lim.add (((hS.mass M).comp hj).const_mul ‖c‖)
  rw [mul_zero,add_zero] at up
  exact ⟨int,squeeze_zero' (Eventually.of_forall fun i => integral_nonneg
    (fun _ => norm_nonneg _))
    (int.mono fun i ig => compare_flat (hS.1 (j i)) d.measurable_region ig c) up⟩

theorem sample_bound {M : ℝ} {g f : Density} (ig : IntegrableOn g (box M))
    (hf : IntegrableOn f (box M)) (b t R : ℝ) :
    ‖sample g b t R M - sample f b t R M‖ ≤ b^2 * ∫ z in box M, ‖g z - f z‖ := by
  have iw (g : Density) (h : IntegrableOn g (box M)) :
      IntegrableOn (fun z => wave b t z * g z) (box M ∩ gate t R) :=
    Integrable.bdd_mul (show IntegrableOn g (box M ∩ gate t R) volume from
      h.mono_set inter_subset_left)
      (show Continuous (wave b t) by unfold wave; fun_prop).aestronglyMeasurable
      (Eventually.of_forall fun z => (norm_wave b t z).le)
  rw [sample,sample,← integral_sub (iw _ ig) (iw _ hf)]
  apply (norm_integral_le_integral_norm _).trans
  simp_rw [← mul_sub,norm_mul,norm_wave,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_set (ig.sub hf).norm
    (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall inter_subset_left))
    (sq_nonneg _)

theorem sample_flat (p : ClosedPhase d.domain d.graph) (hb : 0 < b)
    {M t R : ℝ} (sub : d.region ∩ gate t R ⊆ box M) (c : ℂ) :
    sample (flat d.region c) b t R M = c * sharpWave d.domain d.graph b t R := by
  rw [sample,← epigraph_integral p hb sub,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ d.region <;> simp [flat,hz,mul_comm]

/-- First take the section limit on a fixed box. No continuity of the
indicator of the inclined half-plane with respect to the slope is needed. -/
theorem TraceAt.sharp (tr : TraceAt l G (fun _ => d.region) c)
    (p : ClosedPhase d.domain d.graph) (hb : 0 < b)
    {T : ℝ} (hT : 0 ≤ T) (t : ι → ℝ) (bd : ∀ i, |t i| ≤ T) (R : ℝ) :
    ∀ᶠ M in atTop, Tendsto (fun i => sample (G i) b (t i) R M -
      c * sharpWave d.domain d.graph b (t i) R) l (𝓝 0) := by
  obtain ⟨B,hB,sub⟩ := bounded_gate p T R hT
  filter_upwards [eventually_ge_atTop B] with M hm
  obtain ⟨int,lim⟩ := tr M (hB.trans_le hm)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have u := lim.const_mul (b^2)
  rw [mul_zero] at u
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ u
  filter_upwards [int] with i hi
  rw [← sample_flat p hb (sub M hm (t i) (bd i)) c]
  exact sample_bound hi (flat_integrable d.measurable_region _ _) _ _ _

end Matheron.Contact.Tangential
