import HadamardSplit

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate
noncomputable section
namespace Matheron.Liu

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}
local notation "V" => E →L[ℝ] ℂ

/-! The complexification is the space of real-linear functionals with
complex values. The exponent is t * v(x), with t complex. -/

def ray (K : Set E) (v : V) (t : ℂ) :=
  (volume.real K : ℂ)⁻¹ * exponentialTransform K (t • v)

def centre (K : Set E) : E := (volume.real K)⁻¹ • ∫ x in K, x

def bar (v : V) : V := Complex.conjCLE.toContinuousLinearMap.comp v

theorem vol_pos (hK : Body K) : 0 < volume.real K :=
  ENNReal.toReal_pos ((isOpen_interior.measure_pos volume hK.full).trans_le
    (measure_mono interior_subset)).ne' hK.compact.measure_lt_top.ne

theorem same_volume (eq : covariogram K = covariogram L) : volume.real K = volume.real L := by
  have e : volume K = volume L := by simpa using congrFun eq 0
  exact congrArg ENNReal.toReal e

theorem ray_zero (hK : Body K) (v : V) : ray K v 0 = 1 := by
  simp [ray, exponentialTransform, Complex.real_smul, (vol_pos hK).ne']

theorem ray_reflect (K : Set E) (v : V) (t : ℂ) : ray K (-v) t = ray K v (-t) := by
  have en : (-t) • v = -(t • v) := by ext u; simp
  rw [ray, ray, smul_neg, en]

theorem ray_conj (K : Set E) (v : V) (t : ℂ) : ray K (bar v) t = conj (ray K v (conj t)) := by
  simp only [ray, exponentialTransform, map_mul, map_inv₀, Complex.conj_ofReal, ← integral_conj]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  change Complex.exp (t * conj (v x)) = conj (Complex.exp (conj t * v x))
  rw [← Complex.exp_conj, map_mul, Complex.conj_conj]

theorem ray_identity (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (v : V) (s : ℂ) : ray K v s * ray K v (-s) = ray L v s * ray L v (-s) := by
  have en : (-s) • v = -(s • v) := by ext u; simp
  simp only [ray, en, same_volume eq]
  rw [mul_mul_mul_comm, exponential_product_of_covariogram hK hL eq, mul_mul_mul_comm]

private theorem diff_integral (hK : Body K) (v : V) (s : ℂ) :
    HasDerivAt (fun z : ℂ => exponentialTransform K (z • v))
      (∫ x in K, Complex.exp (s * v x) * v x) s := by
  let F := fun (t : ℂ) (x : E) => Complex.exp (t * v x)
  let D := fun (t : ℂ) (x : E) => F t x * v x
  obtain ⟨R, bound⟩ := ((isCompact_closedBall s 1).prod hK.compact).exists_bound_of_continuousOn
    (f := fun p : ℂ × E => D p.1 p.2) (by unfold D F; fun_prop)
  have hc (z) : Continuous (F z) := by unfold F; fun_prop
  have bd : ∀ᵐ u ∂(volume.restrict K), ∀ z ∈ closedBall s 1, ‖D z u‖ ≤ R := by
    filter_upwards [ae_restrict_mem hK.compact.measurableSet] with u hu z hz
    exact bound (z,u) ⟨hz,hu⟩
  have d : ∀ᵐ u ∂(volume.restrict K), ∀ z ∈ closedBall s 1,
      HasDerivAt (fun t => F t u) (D z u) z := by
    filter_upwards with u z _
    simpa only [one_mul] using! ((hasDerivAt_id' z).mul_const (v u)).cexp
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (closedBall_mem_nhds s zero_lt_one) (Eventually.of_forall fun z => (hc z).aestronglyMeasurable)
    ((hc s).continuousOn.integrableOn_compact hK.compact)
    (show Continuous (D s) by unfold D F; fun_prop).aestronglyMeasurable bd
    (integrableOn_const hK.compact.measure_lt_top.ne) d).2

theorem ray_deriv (hK : Body K) (v : V) : deriv (ray K v) 0 = v (centre K) := by
  have d := ((diff_integral hK v 0).const_mul (volume.real K : ℂ)⁻¹).deriv
  have ix : IntegrableOn (fun x : E => x) K volume :=
    continuous_id.continuousOn.integrableOn_compact hK.compact
  change deriv (ray K v) 0 = _ at d
  rw [d, centre, map_smul, Complex.real_smul, Complex.ofReal_inv, ← v.integral_comp_comm ix]
  simp

theorem ray_bound (hK : Body K) (v : V) {R : ℝ} (bd : ∀ x ∈ K, ‖x‖ ≤ R) (t : ℂ) :
    ‖ray K v t‖ ≤ Real.exp (R * ‖v‖ * ‖t‖) := by
  have hp := vol_pos hK
  rw [ray, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
    inv_mul_le_iff₀ hp, mul_comm (volume.real K)]
  apply norm_setIntegral_le_of_norm_le_const hK.compact.measure_lt_top
  intro x hx
  rw [Complex.norm_exp, Real.exp_le_exp]
  change (t * v x).re ≤ _
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, mul_comm R, mul_comm _ ‖t‖]
  exact mul_le_mul_of_nonneg_left ((v.le_opNorm x).trans
    (mul_le_mul_of_nonneg_left (bd x hx) (norm_nonneg _))) (norm_nonneg _)

theorem ray_valid (hK : Body K) (v : V) : Ray (ray K v) := by
  refine ⟨fun z => ((diff_integral hK v z).const_mul (volume.real K : ℂ)⁻¹).differentiableAt,
    ray_zero hK v, ?_⟩
  obtain ⟨R, bd⟩ := hK.compact.exists_bound_of_continuousOn
    (f := fun x => x) continuous_id.continuousOn
  intro a ha
  refine (Asymptotics.isBigO_of_le _ (fun t => ?_)).trans
    (isBigO_exp_mul_norm_rpow (R * ‖v‖) ha)
  rw [Real.norm_eq_abs, Real.abs_exp, Real.rpow_one]
  exact ray_bound hK v bd t

/-- Jensen's counting estimate, uniform over the direction v. -/
theorem ray_count (hK : Body K) (v : V) {R : ℝ} (hr : 0 ≤ R) (bd : ∀ x ∈ K, ‖x‖ ≤ R)
    {r : ℝ} (pos : 0 < r) :
    (↑(∑ᶠ u, MeromorphicOn.divisor (ray K v) (closedBall 0 r) u) : ℝ) ≤
      (2 * R * ‖v‖ * r) / Real.log 2 := by
  have p2 : 0 < 2*r := by positivity
  have cnt := AnalyticOnNhd.sum_divisor_le (f := ray K v) (c := 0)
    (r := r) (R := 2*r) (M := Real.exp (2*R*‖v‖*r))
    (by simpa [abs_of_pos pos]) (by rw [abs_of_pos p2, abs_of_pos pos]; linarith)
    (Real.one_le_exp_iff.mpr (by positivity))
    (fun z _ => (ray_valid hK v).entire.analyticAt z) (by rw [ray_zero hK]; norm_num)
    (fun z hz => by
      rw [mem_sphere, dist_zero_right, abs_of_pos p2] at hz
      refine (ray_bound hK v bd z).trans ?_
      rw [hz]
      exact le_of_eq (congrArg Real.exp (by ring)))
  rw [abs_of_pos pos, ray_zero hK, norm_one, div_one, Real.log_exp,
    mul_div_cancel_right₀ _ pos.ne'] at cnt
  exact cnt

end Matheron.Liu
