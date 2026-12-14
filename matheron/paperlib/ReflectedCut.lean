import HarmonicComparison

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate BigOperators
noncomputable section
namespace Matheron.Liu

open InnerProductSpace Complex
/-- The reflected term kills the boundary values and the logarithmic
term makes the interior expression nonnegative in a collar. -/
def reflectedWeight (b : ℂ) (d : ℝ) (w : ℂ) : ℝ :=
  (b*w).re * (1 - (d/‖w‖)^2) + 3*d * Real.log (‖w‖/d)

def cutoff (b : ℂ) (d : ℝ) (w : ℂ) : ℝ :=
  if d ≤ ‖w‖ then reflectedWeight b d w else 0

variable {b w : ℂ} {d : ℝ}

theorem reflected_circle (hd : 0 < d) (he : ‖w‖ = d) : reflectedWeight b d w = 0 := by
  simp [reflectedWeight, he, div_self hd.ne']

theorem reflected_harmonic (hd : 0 < d) (hw : w ≠ 0) : HarmonicAt (reflectedWeight b d) w := by
  have inv (z : ℂ) (hz : z ≠ 0) :
      (b*z).re * (d/‖z‖)^2 = (((d : ℂ)^2 * conj b) / z).re := by
    have e : ((d : ℂ)^2 * conj b) / z = ((d/‖z‖)^2 : ℝ) * conj (b*z) := by
      apply (div_eq_iff hz).mpr
      push_cast
      rw [map_mul, mul_assoc, mul_assoc (conj b), mul_comm (conj z) z, mul_conj,
        normSq_eq_norm_sq]
      push_cast
      have ne : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
      field_simp
    rw [e, re_ofReal_mul, conj_re, mul_comm]
  have h : AnalyticAt ℂ (fun z => b*z - ((d : ℂ)^2 * conj b) / z) w := by fun_prop
  have p := (show AnalyticAt ℂ (fun z : ℂ => z / (d : ℂ)) w by fun_prop).harmonicAt_log_norm
    (div_ne_zero hw (by exact_mod_cast hd.ne'))
  apply (harmonicAt_congr_nhds _).mp (h.harmonicAt_re.add (p.const_smul (c := 3*d)))
  filter_upwards [eventually_ne_nhds hw] with z hz
  simp only [reflectedWeight, Pi.add_apply, Pi.smul_apply, smul_eq_mul, norm_div, norm_real,
    Real.norm_eq_abs, abs_of_pos hd, sub_re, ← inv z hz]
  ring

theorem reflected_collar (hb : ‖b‖ = 1) (hd : 0 < d) (hw : d ≤ ‖w‖)
    (hi : ‖w‖ ≤ 2*d) : 0 ≤ reflectedWeight b d w := by
  have h := hd.trans_le hw
  have lb : -‖w‖ ≤ (b*w).re := by
    simpa [norm_mul, hb] using (abs_le.mp (abs_re_le_norm (b*w))).1
  have sq : 0 ≤ 1 - (d/‖w‖)^2 := sub_nonneg.mpr (pow_le_one₀
    (by positivity) ((div_le_one h).mpr hw))
  have L := Real.log_le_sub_one_of_pos (show 0 < d/‖w‖ by positivity)
  rw [← inv_div, Real.log_inv, inv_div] at L
  unfold reflectedWeight
  have aux : 0 ≤ -‖w‖ * (1 - (d/‖w‖)^2) + 3*d * (1 - d/‖w‖) := by
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hi)]
  exact aux.trans (add_le_add (mul_le_mul_of_nonneg_right lb sq)
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))

theorem cutoff_continuous (b : ℂ) (hd : 0 < d) : Continuous (cutoff b d) := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases lt_trichotomy ‖z‖ d with h | h | h
  · exact continuousAt_const.congr
      ((continuous_norm.continuousAt.eventually (gt_mem_nhds h)).mono fun u hu =>
        (ite_eq_right (not_le.mpr hu)).symm)
  all_goals
    have hz : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have c : ContinuousAt (reflectedWeight b d) z := (reflected_harmonic hd hz).1.continuousAt
  · have C := c.tendsto
    rw [reflected_circle hd h] at C
    change Tendsto _ _ (𝓝 (cutoff b d z))
    rw [show cutoff b d z = 0 by simp [cutoff,h,reflected_circle hd h]]
    intro s hs
    change ∀ᶠ u in 𝓝 z, cutoff b d u ∈ s
    have hs' : ∀ᶠ u in 𝓝 z, reflectedWeight b d u ∈ s := C hs
    filter_upwards [hs'] with u hu
    unfold cutoff
    split
    · exact hu
    · exact mem_of_mem_nhds hs
  · exact c.congr ((continuous_norm.continuousAt.eventually (lt_mem_nhds h)).mono
      fun u hu => (ite_eq_left (le_of_lt hu)).symm)


/-- Local holomorphic lower test, including exactly at the cut. -/
theorem cutoff_support (hb : ‖b‖ = 1) (hd : 0 < d) (w : ℂ) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h w ∧ cutoff b d w = (h w).re ∧
      ∀ᶠ u in 𝓝 w, (h u).re ≤ cutoff b d u := by
  rcases le_or_gt ‖w‖ d with hw | hw
  · refine ⟨fun _ => 0, analyticAt_const, ?_, ?_⟩
    · rcases hw.eq_or_lt with he | hl
      · simp [cutoff, he, reflected_circle hd he]
      · simp [cutoff, not_le.mpr hl]
    · filter_upwards [continuous_norm.continuousAt.eventually
        (gt_mem_nhds (show ‖w‖ < 2*d by linarith))] with u hu
      simp only [zero_re, cutoff]
      split
      · exact reflected_collar hb hd ‹_› (le_of_lt hu)
      · exact le_rfl
  · have H := reflected_harmonic (b := b) hd (norm_pos_iff.mp (hd.trans hw))
    obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp H.eventually
    obtain ⟨g,hg,e⟩ := (show HarmonicOnNhd (reflectedWeight b d) (ball w r)
      from fun _ hx => h hx).exists_analyticOnNhd_ball_re_eq
    refine ⟨g,hg _ (mem_ball_self hr), (ite_eq_left hw.le).trans
      (e (mem_ball_self hr)).symm, ?_⟩
    filter_upwards [ball_mem_nhds w hr, continuous_norm.continuousAt.eventually
      (lt_mem_nhds hw)] with u hu hd'
    exact (e hu).trans_le (le_of_eq (ite_eq_left (le_of_lt hd')).symm)

end Matheron.Liu
