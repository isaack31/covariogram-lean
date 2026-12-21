import Laplace
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter Metric FormalMultilinearSeries
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Matheron.SignedCaps

/-! A signed moment estimate recovers the part of a body above a cut.
The logarithm has bounded argument, even at a point of the cut. -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S A B : Set E} {f g : E → ℝ}

def logInt (S : Set E) (f g : E → ℝ) (z : ℂ) :=
  ∫ x in S, (g x : ℂ) * Complex.log (1 - z * (f x : ℂ))

def lower : Set ℂ := {z | z.im < 0}
theorem lower_open : IsOpen lower := isOpen_lt Complex.continuous_im continuous_const

theorem above {z : ℂ} (hz : z.im < 0) {t : ℝ} (ht : 0 < t) :
    0 < (1-z*(t:ℂ)).im := by
  simp only [Complex.sub_im,Complex.one_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_add,zero_sub,neg_pos]
  exact mul_neg_of_neg_of_pos hz ht

set_option maxHeartbeats 650000 in
theorem hol_log (s : IsCompact S) (cf : Continuous f) (cg : Continuous g)
    (pos : ∀ x, 0 < f x) : AnalyticOnNhd ℂ (logInt S f g) lower := by
  let F (z : ℂ) (x : E) := (g x : ℂ) * Complex.log (1-z*(f x : ℂ))
  have ok (x : E) (z : ℂ) (hz : z ∈ lower) : 1-z*(f x : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (above hz (pos x)).ne')
  have hf : ContinuousOn (Function.uncurry F) (lower ×ˢ S) := by
    unfold Function.uncurry F
    exact (by fun_prop : Continuous (fun p : ℂ × E => (g p.2 : ℂ))).continuousOn.mul
      ((by fun_prop : Continuous (fun p : ℂ × E => 1-p.1*(f p.2:ℂ))).continuousOn.clog
        (fun p hp => ok _ _ hp.1))
  have diff (x : E) (z : ℂ) (hz : z ∈ lower) : HasDerivAt (fun t => F t x)
      ((g x : ℂ) * (-(f x : ℂ) / (1-z*(f x:ℂ)))) z := by
    simpa [F] using ((((hasDerivAt_mul_const (f x:ℂ) (x := z)).const_sub 1).clog
      (ok x z hz)).const_mul (g x:ℂ))
  have dc : ContinuousOn (fun p : ℂ × E => fderiv ℂ (fun u => F u p.2) p.1) (lower ×ˢ S) := by
    have d : ContinuousOn (fun p : ℂ × E =>
        (g p.2:ℂ) * (-(f p.2:ℂ) / (1-p.1*(f p.2:ℂ)))) (lower ×ˢ S) := by
      exact ContinuousOn.mul (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop)
        fun p hp => Complex.slitPlane_ne_zero (ok _ _ hp.1))
    have h : ContinuousOn (fun p : ℂ × E => ContinuousLinearMap.toSpanSingleton ℂ
        ((g p.2:ℂ) * (-(f p.2:ℂ) / (1-p.1*(f p.2:ℂ))))) (lower ×ˢ S) := by
      apply continuousOn_clm_apply.mpr
      intro w
      exact continuousOn_const.smul d
    exact h.congr fun p hp => (diff p.2 p.1 hp.1).hasFDerivAt.fderiv
  apply DifferentiableOn.analyticOnNhd _ lower_open
  intro z hz
  exact (hasFDerivAt_integral_of_continuousOn_fderiv (F := F) (𝕜 := ℂ) (μ := volume)
    (lower_open.mem_nhds hz) s s.measurableSet s.measure_lt_top.ne (Subset.refl _) hf
    (fun p _ u hu => (diff p u hu).differentiableAt.differentiableWithinAt) dc).differentiableAt.differentiableWithinAt

def moment (S : Set E) (f g : E → ℝ) (n : ℕ) := ∫ x in S, g x * f x ^ n

theorem small_log (s : IsCompact S) (cf : Continuous f) (cg : Continuous g)
    {z : ℂ} (hz : ∀ x ∈ S, ‖z * (f x : ℂ)‖ ≤ 1/2) :
    HasSum (fun n : ℕ => ((moment S f g n / (n:ℝ) : ℝ) : ℂ) * z^n) (-logInt S f g z) := by
  let F (n : ℕ) (x : E) := (g x : ℂ) * ((z*(f x:ℂ))^n / (n:ℂ))
  have geom := summable_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num) (by norm_num)
  have series : HasSum (fun n => ∫ x in S, F n x)
      (∫ x in S, (g x : ℂ) * -Complex.log (1-z*(f x:ℂ))) := by
    let b (n : ℕ) (x : E) := ‖g x‖ * (1/2:ℝ)^n
    refine hasSum_integral_of_dominated_convergence (F := F) b
      (fun n => (show Continuous (F n) by unfold F; fun_prop).aestronglyMeasurable)
      ?_ (Eventually.of_forall fun x => geom.mul_left _) ?_ ?_
    · intro n
      filter_upwards [ae_restrict_mem s.measurableSet] with x hx
      by_cases zero : n = 0
      · simp [zero,F,b]
      unfold F b
      rw [norm_mul,Complex.norm_real,norm_div,norm_pow,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left ((div_le_self (by positivity)
        (show (1:ℝ) ≤ n by exact_mod_cast Nat.one_le_iff_ne_zero.mpr zero)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hz x hx) n)) (norm_nonneg _)
    · simp only [b,tsum_mul_left]
      exact (cg.norm.continuousOn.integrableOn_compact s).mul_const _
    · filter_upwards [ae_restrict_mem s.measurableSet] with x hx
      exact (Complex.hasSum_taylorSeries_neg_log ((hz x hx).trans_lt (by norm_num))).mul_left _
  simp only [mul_neg,integral_neg] at series
  refine series.congr_fun fun n => ?_
  simp only [moment,Complex.ofReal_div,Complex.ofReal_natCast,← integral_complex_ofReal,
    ← integral_div,← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only [F,Complex.ofReal_mul,Complex.ofReal_pow,mul_pow]; ring)

end Matheron.SignedCaps
