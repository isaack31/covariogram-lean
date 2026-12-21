import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp

/-! Riemann–Lebesgue with a varying exponential tilt on a half-line. -/
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact.Facet

/-- After taking a subsequence, a nonnegative real part has one of two limits. -/
def Regular (z : ℕ → ℂ) : Prop :=
  (∀ j, 0 ≤ (z j).re) ∧
  (Tendsto (fun j => (z j).re) atTop atTop ∨
    ∃ r : ℝ, Tendsto (fun j => (z j).re) atTop (𝓝 r) ∧
      Tendsto (fun j => |(z j).im|) atTop atTop)

theorem regular_subseq {z : ℕ → ℂ} (hz : ∀ j, 0 ≤ (z j).re)
    (hi : Tendsto (fun j => ‖z j‖) atTop atTop) :
    ∃ k : ℕ → ℕ, Regular (z ∘ k) := by
  by_cases h : Tendsto (fun j => (z j).re) atTop atTop
  · exact ⟨id,hz,.inl h⟩
  rw [tendsto_atTop] at h
  push Not at h
  obtain ⟨b,hb⟩ := h
  obtain ⟨k,hk,h⟩ := frequently_iff_seq_forall.mp hb
  obtain ⟨r,_,l,hl,e⟩ := isCompact_Icc.tendsto_subseq
    (show ∀ n : ℕ, (z (k n)).re ∈ Icc 0 b from fun n => ⟨hz _,(h n).le⟩)
  refine ⟨k ∘ l,fun j => hz _,.inr ⟨r,e,?_⟩⟩
  apply tendsto_atTop_mono _ ((tendsto_atTop_add_const_left _ (-b) hi).comp (hk.comp hl.tendsto_atTop))
  intro j
  change -b + ‖z (k (l j))‖ ≤ |(z (k (l j))).im|
  have le := Complex.norm_le_abs_re_add_abs_im (z (k (l j)))
  rw [abs_of_nonneg (hz _)] at le
  linarith [h (l j)]

theorem decay {ν : Measure ℝ} [IsFiniteMeasure ν] (ac : ν ≪ volume)
    (hx : ∀ᵐ x ∂ν, x ≤ 0) {z : ℕ → ℂ} (reg : Regular z) :
    Tendsto (fun j => ∫ x, Complex.exp (z j * (x : ℂ)) ∂ν) atTop (𝓝 0) := by
  obtain ⟨hz,hu | ⟨r,hr,hi⟩⟩ := reg
  · have ne : ∀ᵐ x ∂ν, x ≠ 0 := by
      rw [ae_iff]
      simpa only [not_not, ofPred_eq_eq_singleton] using ac (measure_singleton (0:ℝ))
    have goal := tendsto_integral_of_dominated_convergence (μ := ν)
      (F := fun j x => Complex.exp (z j * (x : ℂ))) (f := fun _ => (0:ℂ)) (fun _ => (1:ℝ))
      (fun j => by fun_prop) (integrable_const _) (fun j => by
        filter_upwards [hx] with x h
        rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          sub_zero, Real.exp_le_one_iff]
        exact mul_nonpos_of_nonneg_of_nonpos (hz j) h) (by
        filter_upwards [hx,ne] with x h hn
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simp only [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]
        exact Real.tendsto_exp_atBot.comp (hu.atTop_mul_const_of_neg (lt_of_le_of_ne h hn)))
    rwa [integral_zero] at goal
  let w (j : ℕ) := -(z j).im / (2 * Real.pi)
  let P (j : ℕ) (x : ℝ) := Complex.exp (↑((z j).im * x) * Complex.I)
  let A (a x : ℝ) := Complex.exp (↑(a*x) : ℂ)
  have hw : Tendsto w atTop (cocompact ℝ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simpa only [w, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_pos (show 0 < 2*Real.pi by positivity)] using
      hi.atTop_div_const (show 0 < 2*Real.pi by positivity)
  have pn (j : ℕ) (x : ℝ) : ‖P j x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have bd (j : ℕ) (a : ℝ) (ha : 0 ≤ a) : ∀ᵐ x ∂ν, ‖P j x * A a x‖ ≤ 1 := by
    filter_upwards [hx] with x h
    unfold A
    rw [norm_mul, pn, one_mul, Complex.norm_exp, Complex.ofReal_re, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos ha h
  have ib (j : ℕ) (a : ℝ) (ha : 0 ≤ a) : Integrable (fun x => P j x * A a x) ν :=
    Integrable.of_bound (by unfold P A; fun_prop) 1 (bd j a ha)
  let g (x : ℝ) : ℂ := (ν.rnDeriv volume x).toReal • A r x
  have hf : Tendsto (fun j => ∫ x, P j x * A r x ∂ν) atTop (𝓝 0) := by
    refine ((Real.tendsto_integral_exp_smul_cocompact g).comp hw).congr fun j => ?_
    rw [Function.comp_apply, ← integral_rnDeriv_smul (f := fun x => P j x * A r x) ac]
    apply integral_congr_ae
    filter_upwards with x
    have freq : 2 * Real.pi * -(x * w j) = (z j).im * x := by
      unfold w
      field_simp [Real.pi_ne_zero]
    change (Real.fourierChar (-(x * w j)) : ℂ) * g x = _
    simp only [Real.fourierChar_apply, freq, P, g, Complex.real_smul]
    ring
  have pr : 0 ≤ r := ge_of_tendsto hr (Eventually.of_forall hz)
  let F (j : ℕ) (x : ℝ) := P j x * A (z j).re x - P j x * A r x
  have lim (x : ℝ) : Tendsto (fun j => F j x) atTop (𝓝 0) := by
    have ht : Tendsto (fun j => A (z j).re x) atTop (𝓝 (A r x)) :=
      (show Continuous (fun u => A u x) by unfold A; fun_prop).continuousAt.tendsto.comp hr
    have h := (ht.sub (tendsto_const_nhds (x := A r x))).norm
    rw [sub_self, norm_zero] at h
    refine squeeze_zero_norm' (Eventually.of_forall fun j => ?_) h
    simp only [F, ← mul_sub, norm_mul, pn, one_mul, le_refl]
  have hd := tendsto_integral_of_dominated_convergence (μ := ν) (F := F)
    (f := fun _ => (0:ℂ)) (fun _ => (2:ℝ))
    (fun j => ((ib j _ (hz j)).sub (ib j _ pr)).aestronglyMeasurable)
    (integrable_const _) (fun j => ((bd j _ (hz j)).and (bd j _ pr)).mono fun x h =>
      (norm_sub_le _ _).trans ((add_le_add h.1 h.2).trans_eq (by norm_num)))
    (Eventually.of_forall lim)
  rw [integral_zero] at hd
  have hs := hd.add hf
  rw [zero_add] at hs
  refine hs.congr fun j => ?_
  unfold F
  rw [integral_sub (ib j _ (hz j)) (ib j _ pr), sub_add_cancel]
  apply integral_congr_ae
  filter_upwards with x
  unfold P A
  rw [← Complex.exp_add]
  congr 1
  calc
    _ = (((z j).re : ℂ) + ((z j).im : ℂ) * Complex.I) * (x:ℂ) := by push_cast; ring
    _ = _ := by rw [Complex.re_add_im]

end Matheron.Contact.Facet
