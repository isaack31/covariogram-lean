import PWGaussian
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

open MeasureTheory Set Metric Filter
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate
noncomputable section
namespace Matheron.Liu

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "V" => E →L[ℝ] ℂ

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem inverse_ae {f : E → ℂ} (h : Integrable f) (s : MemLp f 2) :
    ⇑(𝓕⁻ (s.toLp f) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume] 𝓕⁻ f := by
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ h.continuous_fourierInv.locallyIntegrable
    fun φ => ?_
  rw [← Lp.fourierInv_toTemperedDistribution_eq]
  exact Lp.fourierInv_toTemperedDistribution_apply _ h s.coeFn_toLp φ

/-- Almost everywhere, one sequence of Gaussian inverses converges to
the inverse in L². The same subsequence works at all observation points
outside a null set. -/
theorem inverse_damp {f : E → ℂ} (s : MemLp f 2)
    (hi : ∀ t : ℝ, 0 < t → Integrable (damp f t)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∀ᵐ x ∂volume,
      Tendsto (fun n => 𝓕⁻ (damp f ((j n : ℝ)+1)) x) atTop
        (𝓝 ((𝓕⁻ (s.toLp f) : Lp ℂ 2 (volume : Measure E)) x)) := by
  let u := fun n : ℕ => damp f ((n:ℝ)+1)
  have bd (n : ℕ) : ∀ᵐ x ∂volume, ‖u n x‖ ≤ ‖f x‖ := by
    filter_upwards with x
    unfold u
    rw [damp, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by apply neg_nonpos.mpr; positivity) (sq_nonneg _)))
  have a (n : ℕ) : MemLp (u n) 2 := s.mono (hi _ (by positivity : 0 < (n : ℝ)+1)).1 (bd n)
  have lim : ∀ᵐ x ∂volume, Tendsto (fun n => u n x) atTop (𝓝 (f x)) := by
    filter_upwards with x
    have top : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) (fun n => le_add_of_nonneg_right zero_le_one)
        tendsto_natCast_atTop_atTop
    have h := (top.inv_tendsto_atTop.neg.mul_const (‖x‖^2)).rexp
    simpa [u, damp] using (Complex.continuous_ofReal.continuousAt.tendsto.comp h).mul_const (f x)
  have tl := TauCeti.tendsto_toLp_of_ae_tendsto_of_norm_le (by norm_num) a s.coeFn_toLp bd lim
  have inv : Tendsto (fun n => (𝓕⁻ ((a n).toLp (u n)) : Lp ℂ 2 (volume : Measure E)))
      atTop (𝓝 (𝓕⁻ (s.toLp f))) :=
    (FourierTransform.continuous_fourierInv.tendsto _).comp tl
  obtain ⟨j,hj,conv⟩ := (tendstoInMeasure_of_tendsto_Lp inv).exists_seq_tendsto_ae
  have eq : ∀ᵐ x ∂volume, ∀ n : ℕ,
      (𝓕⁻ ((a n).toLp (u n)) : Lp ℂ 2 (volume : Measure E)) x = 𝓕⁻ (u n) x :=
    ae_all_iff.mpr fun n => inverse_ae (hi _ (by positivity : 0 < (n : ℝ)+1)) (a n)
  refine ⟨j,hj,?_⟩
  filter_upwards [conv,eq] with x hx ex
  exact hx.congr' (.of_forall fun n => ex (j n))

theorem compact_of_damp {f : E → ℂ} (c : Continuous f) (s : MemLp f 2)
    (hr : ∀ ξ, f (-ξ) = conj (f ξ)) {C : Set E} (hC : Body C)
    (hi : ∀ t : ℝ, 0 < t → Integrable (damp f t))
    (far : ∀ x ∉ C, Tendsto (fun t => 𝓕⁻ (damp f t) x) atTop (𝓝 0)) :
    ∃ g : E → ℝ, MemLp g 2 (volume.restrict C) ∧ ∀ ξ, 𝓕 (tilted C g 0) ξ = f ξ := by
  let v : Lp ℂ 2 (volume : Measure E) := 𝓕⁻ (s.toLp f)
  let g := fun x => (v x).re
  have hg : MemLp g 2 (volume.restrict C) :=
    (Lp.memLp v).re.mono_measure Measure.restrict_le_self
  obtain ⟨j,hj,h⟩ := inverse_damp s hi
  have eq : ⇑v =ᵐ[volume] tilted C g 0 := by
    filter_upwards [h] with x hx
    by_cases hxc : x ∈ C
    · have real (t : ℝ) : conj (𝓕⁻ (damp f t) x) = 𝓕⁻ (damp f t) x := by
        rw [Real.conj_fourierInv_apply]
        have e : (fun ξ => conj (damp f t (-ξ))) = damp f t := by
          funext ξ
          simp only [damp,hr,norm_neg,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
        rw [e]
      have hreal : conj (v x) = v x := tendsto_nhds_unique
        ((continuous_star.continuousAt.tendsto.comp hx).congr'
          (.of_forall fun n => real ((j n : ℝ)+1))) hx
      simp [tilted,hxc,Tilt,g,Complex.conj_eq_iff_re.mp hreal]
    · have top : Tendsto (fun n => (j n : ℝ)+1) atTop atTop :=
        tendsto_atTop_mono (f := fun n => (j n : ℝ)) (fun n => le_add_of_nonneg_right zero_le_one)
          (tendsto_natCast_atTop_atTop.comp hj.tendsto_atTop)
      rw [tilted,indicator_of_notMem hxc]
      exact tendsto_nhds_unique hx ((far x hxc).comp top)
  let _ : IsFiniteMeasure (volume.restrict C) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hC.compact.measure_lt_top⟩
  have int : Integrable (tilted C g 0) := by
    simp only [tilted,Tilt,inner_zero_left,Real.exp_zero,one_mul]
    exact (integrable_indicator_iff hC.compact.measurableSet).mpr (hg.ofReal.integrable (by norm_num))
  have hs : MemLp (tilted C g 0) 2 := (Lp.memLp v).ae_eq eq
  have ev : hs.toLp _ = v := Lp.ext (hs.coeFn_toLp.trans eq.symm)
  have ef := (int.coeFn_fourier_toLp hs).symm
  rw [ev, show v = 𝓕⁻ (s.toLp f) from rfl, FourierTransform.fourier_fourierInv_eq] at ef
  exact ⟨g,hg,congrFun ((int.continuous_fourier.ae_eq_iff_eq volume c).mp
    (ef.trans s.coeFn_toLp))⟩

end Matheron.Liu
