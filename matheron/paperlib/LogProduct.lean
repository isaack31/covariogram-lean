import HadamardSplit

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate BigOperators
noncomputable section
namespace Matheron.Liu

/-! Logarithmic coefficients of a genus-one product. The logarithm is
formed on a small disk on each line. Summability over the zeros and the
Taylor degree is proved before the two summations are exchanged. -/

variable {m : ℂ → ℕ} {f : ℂ → ℂ}

def powerMoment (m : ℂ → ℕ) (k : ℕ) := ∑' a : ℂ, (m a : ℂ) * (a⁻¹)^k

def logProduct (m : ℂ → ℕ) (t : ℂ) :=
  ∑' a : ℂ, (m a : ℂ) * (Complex.log (1 - a⁻¹ * t) + a⁻¹ * t)

def Small (m : ℂ → ℕ) (t : ℂ) : Prop :=
  ∀ a, m a ≠ 0 → ‖a⁻¹ * t‖ ≤ 1/2

theorem Ray.small (hf : Ray f) (sub : ∀ a, m a ≤ mult f a) :
    ∀ᶠ t : ℂ in 𝓝 0, Small m t := by
  have hn := hf.entire.continuous.continuousAt (x := 0)
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp
    (hn.preimage_mem_nhds (isOpen_ne.mem_nhds (show f 0 ≠ 0 by rw [hf.at_zero]; norm_num)))
  filter_upwards [ball_mem_nhds (0 : ℂ) (half_pos hr)] with t ht
  intro a ha
  have l : r ≤ ‖a‖ := by
    by_contra! e
    have ne : f a ≠ 0 := h (by simpa using e : a ∈ ball (0:ℂ) r)
    have z := sub a
    rw [hf.mult_eq, analyticOrderAt_eq_zero.mpr (Or.inr ne)] at z
    exact ha (Nat.eq_zero_of_le_zero z)
  rw [mem_ball, dist_zero_right] at ht
  rw [norm_mul, norm_inv, inv_mul_le_iff₀ (lt_of_lt_of_le hr l)]
  linarith

private def entry (m : ℂ → ℕ) (t a : ℂ) (n : ℕ) :=
  (m a : ℂ) * (- ((a⁻¹ * t)^(n+2) / ((n+2 : ℕ) : ℂ)))

private theorem small_entry {t : ℂ} (ht : Small m t) (a : ℂ) :
    HasSum (entry m t a) ((m a : ℂ) * (Complex.log (1 - a⁻¹*t) + a⁻¹*t)) := by
  by_cases ha : m a = 0
  · have eq : entry m t a = fun _ => 0 := by ext n; simp [entry, ha]
    simp [eq,ha]
  have lt : ‖a⁻¹*t‖ < 1 := lt_of_le_of_lt (ht a ha) (by norm_num)
  have ss := ((hasSum_nat_add_iff' 2).mpr (Complex.hasSum_taylorSeries_neg_log lt)).neg
  have eq : -(-Complex.log (1-a⁻¹*t) -
      ∑ i ∈ Finset.range 2, (a⁻¹*t)^i / (i : ℂ)) = Complex.log (1-a⁻¹*t) + a⁻¹*t := by
    simp [Finset.sum_range_succ, add_comm]
  rw [eq] at ss
  exact ss.mul_left (m a : ℂ)

private theorem double_sum (hm : SquareSum m) {t : ℂ} (ht : Small m t) :
    Summable (Function.uncurry (entry m t)) := by
  have geom := summable_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num) (by norm_num)
  have both := (hm.mul_right (‖t‖^2)).mul_of_nonneg geom
    (fun _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (sq_nonneg _))
    (fun _ => by dsimp; positivity)
  refine Summable.of_norm_bounded both ?_
  rintro ⟨a,n⟩
  change ‖entry m t a n‖ ≤ (m a:ℝ) * ‖a⁻¹‖^2 * ‖t‖^2 * (1/2)^n
  by_cases ha : m a = 0
  · simp [ha,entry]
  rw [entry, norm_mul, Complex.norm_natCast, norm_neg, norm_div, norm_pow,
    Complex.norm_natCast, pow_add, mul_comm (‖a⁻¹*t‖^n)]
  refine (mul_le_mul_of_nonneg_left (div_le_self (by positivity)
    (show (1:ℝ) ≤ ((n+2:ℕ):ℝ) by norm_num; linarith)) (Nat.cast_nonneg _)).trans ?_
  have e : ‖a⁻¹*t‖^2 = ‖a⁻¹‖^2 * ‖t‖^2 := by rw [norm_mul, mul_pow]
  rw [e, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ht a ha) n) (by positivity)

theorem SquareSum.exp_logProduct (hm : SquareSum m) {t : ℂ} (ht : Small m t) :
    Complex.exp (logProduct m t) = canonical m t := by
  have sum : HasSum (fun a => (m a:ℂ) * (Complex.log (1-a⁻¹*t) + a⁻¹*t)) (logProduct m t) := by
    have h := (double_sum hm ht).prod
    exact (h.congr (fun a => (small_entry ht a).tsum_eq)).hasSum
  refine sum.cexp.unique ((hm.prod t).congr_fun ?_)
  intro a
  rw [Function.comp_apply, Complex.exp_nat_mul]
  by_cases ha : m a = 0
  · simp [ha]
  have ne : 1 - a⁻¹*t ≠ 0 := sub_ne_zero.mpr (by
    intro he
    have l := ht a ha
    rw [← he, norm_one] at l
    norm_num at l)
  rw [Complex.exp_add, Complex.exp_log ne, Complex.weierstrassFactor_one_left]

theorem SquareSum.log_series (hm : SquareSum m) {t : ℂ} (ht : Small m t) :
    HasSum (fun n : ℕ => t^(n+2) * (-(powerMoment m (n+2) / ((n+2:ℕ):ℂ))))
      (logProduct m t) := by
  have d := double_sum hm ht
  have ss := d.prod_symm.prod.hasSum
  have eq : (∑' n, ∑' a, entry m t a n) = logProduct m t := by
    rw [d.tsum_comm]
    exact tsum_congr fun a => (small_entry ht a).tsum_eq
  rw [← eq]
  refine ss.congr_fun fun n => ?_
  change _ = ∑' a, entry m t a n
  unfold powerMoment
  rw [← tsum_div_const, ← tsum_neg, ← tsum_mul_left]
  refine tsum_congr fun a => ?_
  rw [entry, mul_pow]
  ring

end Matheron.Liu
