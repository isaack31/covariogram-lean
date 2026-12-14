import ReflectedProducts

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate BigOperators
noncomputable section
namespace Matheron.Liu

/-! Bounds for any conjugation-invariant part of the zero divisor
of a real Laplace transform. No zero-counting asymptotic is needed. -/

variable {f : ℂ → ℂ} {m : ℂ → ℕ} {R : ℝ}

theorem LaplaceRay.sub_bound (hf : LaplaceRay f R) (sub : ∀ a, m a ≤ mult f a)
    (s : Finset ℂ) {r : ℝ} (hr : 0 ≤ r) :
    majorProd m s r ≤ Real.exp (2 * R * r) := by
  refine le_trans ?_ (hf.major_bound s hr)
  exact Finset.prod_le_prod₀ (fun a _ => pow_nonneg (zero_le_one.trans (major_ge _ hr)) _)
    fun a _ => pow_le_pow_right₀ (major_ge _ hr) (sub a)

/-- Extract the contribution of the linear exponential corrections by
rescaling the finite product before taking a limit. -/
theorem LaplaceRay.linear_bound (hf : LaplaceRay f R) (sub : ∀ a, m a ≤ mult f a)
    (s : Finset ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (∏ a ∈ s, Real.exp (2 * |(a⁻¹).re| * r) ^ m a) ≤ Real.exp (2 * R * r) := by
  let d := fun a : ℂ => 2 * |(a⁻¹).re| * r
  let b := fun (a : ℂ) (k : ℕ) => (1 + d a / (k:ℝ)) ^ k
  have lim : Tendsto (fun k : ℕ => ∏ a ∈ s, b a k ^ m a) atTop
      (𝓝 (∏ a ∈ s, Real.exp (d a) ^ m a)) :=
    tendsto_finsetProd s (fun a _ => (Real.tendsto_one_add_div_pow_exp (d a)).pow _)
  apply le_of_tendsto lim
  filter_upwards [eventually_gt_atTop 0] with k hk
  have pk : (0:ℝ) < k := by exact_mod_cast hk
  have h := pow_le_pow_left₀ (show 0 ≤ majorProd m s (r / k) from
    Finset.prod_nonneg (fun a _ => pow_nonneg (zero_le_one.trans (major_ge _ (by positivity))) _))
    (hf.sub_bound sub s (show 0 ≤ r / (k:ℝ) by positivity)) k
  rw [← Real.exp_nat_mul, show (k : ℝ) * (2 * R * (r / k)) = 2 * R * r by field_simp,
    majorProd, ← Finset.prod_pow] at h
  refine le_trans (Finset.prod_le_prod₀ (fun a _ => ?_) (fun a _ => ?_)) h
  · unfold b d
    positivity
  · unfold b d
    rw [pow_right_comm]
    apply pow_le_pow_left₀ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_div_assoc]
    exact le_add_of_nonneg_right (by positivity)

theorem weierstrass_pair_bound (c z : ℂ) :
    ‖Complex.weierstrassFactor 1 (c*z) * Complex.weierstrassFactor 1 (c*conj z)‖ ≤
      major c ‖z‖ * Real.exp (2 * |c.re| * ‖z‖) := by
  have add : c + conj c = ((2*c.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp; ring
  have norm : ‖c + conj c‖ = 2 * |c.re| := by
    rw [add, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have poly : ‖(1-c*z)*(1-conj c*z)‖ ≤ major c ‖z‖ := by
    rw [show (1-c*z)*(1-conj c*z) = 1 - (c+conj c)*z + c*conj c*z^2 by ring]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · simpa only [norm_one, norm_mul, norm] using norm_sub_le (1:ℂ) ((c+conj c)*z)
    · rw [norm_mul, norm_mul, Complex.norm_conj, norm_pow, ← sq]
  have e : ((c+conj c)*z).re ≤ 2 * |c.re| * ‖z‖ := by
    simpa only [norm_mul,norm] using Complex.re_le_norm ((c+conj c)*z)
  rw [Complex.weierstrassFactor_one_left, Complex.weierstrassFactor_one_left,
    norm_mul, ← Complex.norm_conj ((1-c*conj z)*_), map_mul, map_sub, map_one, map_mul,
    Complex.conj_conj, ← Complex.exp_conj, map_mul, Complex.conj_conj, ← norm_mul,
    mul_mul_mul_comm, ← Complex.exp_add, ← add_mul, norm_mul, Complex.norm_exp]
  exact mul_le_mul poly (Real.exp_le_exp.mpr e) (Real.exp_pos _).le
    ((norm_nonneg _).trans poly)

/-- Global growth on the parameter plane for any invariant canonical subproduct. -/
theorem LaplaceRay.subproduct (hf : LaplaceRay f R) (sub : ∀ a, m a ≤ mult f a)
    (sym : ∀ a, m (conj a) = m a) (z : ℂ) :
    ‖canonical m z‖ ≤ Real.exp (2 * R * ‖z‖) := by
  have sqr := hf.toRay.sums.mono sub
  have lim := ((sqr.prod z).mul (sqr.prod (conj z))).norm
  have eq := canonical_conj sqr z
  rw [show (fun a => m (conj a)) = m from funext sym] at eq
  have nm : ‖canonical m z‖ = ‖canonical m (conj z)‖ := by
    rw [eq, Complex.norm_conj]
  have b : ‖canonical m z * canonical m (conj z)‖ ≤
      Real.exp (2 * R * ‖z‖) * Real.exp (2 * R * ‖z‖) := by
    apply le_of_tendsto lim
    filter_upwards with s
    have lhs := hf.sub_bound sub s (norm_nonneg z)
    have rhs := hf.linear_bound sub s (norm_nonneg z)
    refine le_trans ?_ (mul_le_mul lhs rhs
      (Finset.prod_nonneg fun _ _ => by positivity) (Real.exp_pos _).le)
    rw [majorProd, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro a _
    rw [← mul_pow, ← mul_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (weierstrass_pair_bound _ _) _
  rw [norm_mul, ← nm, ← sq, ← sq] at b
  exact le_of_sq_le_sq b (Real.exp_pos _).le

end Matheron.Liu
