import SupportLimits
import SupportMoment

/-! A zero at an integral multiple of π forces the entire upper
support profile onto the same phase grid. -/
open Set MeasureTheory Filter
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Profile
local notation "P" => ℝ × ℝ
variable {C : Set P}

theorem Width.sin_ne_zero (k : Width C 1) (sym : -C=C) {r : ℝ} (pr : 0 < r)
    (zero : moment C r = 0)
    (escape : ¬ ∀ᵐ t : ℝ, Real.cos (r*(1-absc C t)) = 1 ∨ Real.cos (r*(1+absc C t)) = 1) :
    Real.sin r ≠ 0 := by
  intro hs
  have sq := Real.sin_sq_add_cos_sq r
  rw [hs,zero_pow (by decide : 2 ≠ 0),zero_add] at sq
  let F (t : ℝ) := 1 - Real.cos (r*(1-absc C t))
  have nn (t : ℝ) : 0 ≤ F t := sub_nonneg.mpr (Real.cos_le_one _)
  have int (N : ℝ) : IntegrableOn F (Icc (-N) N) := by
    refine Integrable.mono' (integrableOn_const (μ := volume) (C := (2 : ℝ))
      (s := Icc (-N) N) measure_Icc_lt_top.ne) ?_ ?_
    · have h := k.mono.measurable
      unfold F
      exact (measurable_const.sub (measurable_const.mul (measurable_const.sub h)).cos).aestronglyMeasurable
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_nonneg (nn t)]
    unfold F
    linarith [Real.neg_one_le_cos (r*(1-absc C t))]
  have eq (N : ℝ) : (∫ t in Icc (-N) N, F t) =
      (-Real.cos r/2) * (oscillation C 1 r N + oscillation (-C) 1 r N) := by
    rw [sym,← two_mul,← mul_assoc,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    unfold oscillation
    rw [mul_one,hs,mul_zero,zero_mul,zero_add,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    unfold F
    rw [mul_sub,mul_one,Real.cos_sub,hs,zero_mul,add_zero]
    nlinarith only [sq]
  have lim : Tendsto (fun N => ∫ t in Icc (-N) N, F t) atTop (𝓝 0) := by
    simp_rw [eq]
    simpa only [zero,mul_zero] using (k.moment_limit pr).const_mul (-Real.cos r/2)
  have van (n : ℕ) : ∀ᵐ t : ℝ, t ∈ Icc (-(n:ℝ)) n → F t = 0 := by
    apply (ae_restrict_iff' measurableSet_Icc).mp
    apply (integral_eq_zero_iff_of_nonneg nn (int n)).mp
    apply le_antisymm _ (integral_nonneg nn)
    apply ge_of_tendsto lim
    filter_upwards [eventually_ge_atTop (n:ℝ)] with N hN
    exact setIntegral_mono_set (int N) (ae_of_all _ nn)
      (Eventually.of_forall (Icc_subset_Icc (neg_le_neg hN) hN))
  apply escape
  filter_upwards [ae_all_iff.mpr van] with t ht
  obtain ⟨n,hn⟩ := exists_nat_gt |t|
  exact Or.inl (sub_eq_zero.mp (ht n (abs_le.mp hn.le))).symm

end Matheron.Profile
