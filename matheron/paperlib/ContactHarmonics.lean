import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination

open Filter Set
open scoped Topology

namespace Matheron.Contact

/-- A nonconstant boundary modulus cannot agree with a strict contraction
of itself on the whole positive half-line. -/
theorem dilation_gap {F : ℝ → ℝ} (hc : ContinuousAt F 0)
    {t a : ℝ} (ht : 0 < t) (hne : F t ≠ F 0) (ha : 0 ≤ a) (hlt : a < 1) :
    ∃ r > 0, F r ≠ F (a * r) := by
  by_contra! h
  have fixed (k : ℕ) : F (a ^ k * t) = F t := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      rcases (mul_nonneg (pow_nonneg ha k) ht.le).eq_or_lt with hz | hz
      · rw [← hz, mul_zero]
        exact (congrArg F hz).trans ih
      exact (h _ hz).symm.trans ih
  have lim : Tendsto (fun k : ℕ => a ^ k * t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha hlt).mul_const t
  have constant : Tendsto (fun k : ℕ => F (a ^ k * t)) atTop (𝓝 (F t)) := by
    simp only [fixed]
    exact tendsto_const_nhds
  exact hne (tendsto_nhds_unique constant (hc.tendsto.comp lim))

/-- At opposite contacts, A, B and C, D are the two pairs of section
covariogram transforms. The constant Fourier coefficient gives `mean`.
Multiplying the two first-harmonic identities gives `cross`. The branch
holds on the entire real frequency space, including at the spectral zeros. -/
theorem harmonic_alternative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B C D : E → ℝ} {u v : ℝ} (hu : u ≠ 0)
    (hA : AnalyticOnNhd ℝ A univ) (hC : AnalyticOnNhd ℝ C univ)
    (hD : AnalyticOnNhd ℝ D univ)
    (mean : ∀ x, u * (A x - C x) + v * (B x - D x) = 0)
    (cross : v ≠ 0 → ∀ x, A x * B x = C x * D x) :
    (A = C ∧ (v ≠ 0 → B = D)) ∨
      (v ≠ 0 ∧ ∀ x, u * A x = v * D x) := by
  by_cases same : A = C
  · refine Or.inl ⟨same, fun hv => ?_⟩
    ext x
    have e := mean x
    rw [same, sub_self, mul_zero, zero_add] at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hv)
  obtain ⟨x, hx⟩ := Function.ne_iff.mp same
  have hv : v ≠ 0 := by
    intro h
    have e := mean x
    rw [h, zero_mul, add_zero] at e
    exact hx (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hu))
  have nz := ((hA.sub hC) x (mem_univ _)).continuousAt.eventually_ne (sub_ne_zero.mpr hx)
  have he : (fun y => u * A y) =ᶠ[𝓝 x] fun y => v * D y := by
    filter_upwards [nz] with y hy
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (A y - C y) * (u * A y - v * D y) = 0 from ?_)).resolve_left hy
    linear_combination A y * mean y - v * cross hv y
  have left : AnalyticOnNhd ℝ (fun y => u * A y) univ := analyticOnNhd_const.mul hA
  have right : AnalyticOnNhd ℝ (fun y => v * D y) univ := analyticOnNhd_const.mul hD
  exact Or.inr ⟨hv, congrFun (left.eq_of_eventuallyEq right he)⟩

/-- The zero-frequency value is squared volume, while inversion at zero
gives volume. A weighted identity at all frequencies thus forces both the
weights and the volumes to agree. -/
theorem balanced_weights {E : Type*} [Zero E] {A D : E → ℝ} {m n u v : ℝ}
    (hu : u ≠ 0) (hm : 0 < m) (hn : 0 < n)
    (hA : A 0 = m ^ 2) (hD : D 0 = n ^ 2)
    (spectra : ∀ x, u * A x = v * D x) (volume : u * m = v * n) :
    u = v ∧ m = n ∧ A = D := by
  have sq := spectra 0
  rw [hA, hD] at sq
  have eq : m = n := by
    apply mul_left_cancel₀ (mul_ne_zero hu hm.ne')
    linear_combination sq - n * volume
  rw [eq] at volume
  have weights := mul_right_cancel₀ hn.ne' volume
  refine ⟨weights, eq, ?_⟩
  ext x
  exact mul_left_cancel₀ hu ((spectra x).trans (congrArg (· * D x) weights.symm))

end Matheron.Contact
