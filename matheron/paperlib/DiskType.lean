import Rays

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate
noncomputable section
namespace Matheron.Liu

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "V" => E →L[ℝ] ℂ

/-! The maximum principle upgrades an exponential estimate on complex
multiples of real forms to one on the entire complex dual. -/

def RealType (H : V → ℂ) (R : ℝ) : Prop :=
  ∀ u : V, bar u = u → ∀ t : ℂ, ‖H (t • u)‖ ≤ Real.exp (R * ‖t • u‖)

def FiniteType (H : V → ℂ) : Prop :=
  ∃ A R : ℝ, 0 ≤ A ∧ 0 ≤ R ∧ ∀ v : V, ‖H v‖ ≤ A * Real.exp (R * ‖v‖)

theorem bar_apply (v : V) (x : E) : bar v x = conj (v x) := rfl

theorem bar_norm_le (v : V) : ‖bar v‖ ≤ ‖v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [bar_apply, Complex.norm_conj]
  exact v.le_opNorm x

theorem bar_continuous : Continuous (bar (E := E)) := by
  unfold bar
  exact continuous_const.clm_comp continuous_id

private theorem rim (v : V) (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ u : V, bar u = u ∧ v + z^2 • bar v = z • u ∧ ‖z • u‖ ≤ 2 * ‖v‖ := by
  let u := conj z • v + z • bar v
  have real : bar u = u := by
    apply ContinuousLinearMap.ext
    intro x
    change conj (conj z * v x + z * conj (v x)) = conj z * v x + z * conj (v x)
    rw [map_add, map_mul, map_mul, Complex.conj_conj, Complex.conj_conj, add_comm]
  have e : z * conj z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  have eq : v + z^2 • bar v = z • u := by
    unfold u
    rw [smul_add, smul_smul, smul_smul, e, one_smul, pow_two]
  refine ⟨u,real,eq,?_⟩
  rw [← eq, two_mul]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, norm_pow, hz, one_pow, one_mul]
  exact bar_norm_le v

theorem disk_bound_of_mono {H : V → ℂ} (ha : AnalyticOnNhd ℂ H univ)
    {b : ℝ → ℝ} (mono : MonotoneOn b (Ici 0))
    (bound : ∀ u : V, bar u = u → ∀ t : ℂ, ‖H (t • u)‖ ≤ b ‖t • u‖)
    (v : V) : ‖H v‖ ≤ b (2 * ‖v‖) := by
  let f := fun z : ℂ => H (v + z^2 • bar v)
  have diff : Differentiable ℂ f := by
    have d : Differentiable ℂ H := fun x => (ha x (mem_univ _)).differentiableAt
    have c : Differentiable ℂ (fun z : ℂ => v + z^2 • bar v) := by fun_prop
    exact d.comp c
  have circle (z : ℂ) (hz : z ∈ frontier (closedBall (0:ℂ) 1)) :
      ‖f z‖ ≤ b (2 * ‖v‖) := by
    rw [frontier_closedBall _ one_ne_zero, mem_sphere, dist_zero_right] at hz
    obtain ⟨u,hu,eq,le⟩ := rim v z hz
    unfold f
    rw [eq]
    exact (bound u hu z).trans (mono (norm_nonneg _) (mem_Ici.mpr (by positivity)) le)
  have at0 := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall
    diff.diffContOnCl circle (subset_closure (mem_closedBall_self zero_le_one))
  have zero : (0:ℂ) • bar v = 0 := by ext x; simp
  simpa [f, zero] using at0

theorem disk_bound {H : V → ℂ} (ha : AnalyticOnNhd ℂ H univ)
    {R : ℝ} (pos : 0 ≤ R) (bound : RealType H R) (v : V) :
    ‖H v‖ ≤ Real.exp (2*R * ‖v‖) := by
  rw [mul_assoc, mul_left_comm]
  exact disk_bound_of_mono (b := fun r => Real.exp (R * r)) ha
    (fun _ _ _ _ le => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left le pos)) bound v

/-- An exponential correction by a real spatial vector preserves the
finite type, with an explicit cost in the exponent. -/
theorem corrected_type {H : V → ℂ} (ha : AnalyticOnNhd ℂ H univ)
    {R : ℝ} (pos : 0 ≤ R) (bound : RealType H R) (c : E) (m : ℂ) :
    FiniteType (fun v => m * Complex.exp (v c) * H v) := by
  refine ⟨‖m‖, ‖c‖ + 2 * R, norm_nonneg _, by positivity, fun v => ?_⟩
  rw [norm_mul, norm_mul, Complex.norm_exp, add_mul, Real.exp_add, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have le : (v c).re ≤ ‖c‖ * ‖v‖ := by
    rw [mul_comm]
    exact (Complex.re_le_norm _).trans (v.le_opNorm c)
  exact mul_le_mul (Real.exp_le_exp.mpr le) (disk_bound ha pos bound v) (norm_nonneg _)
    (Real.exp_pos _).le

end Matheron.Liu
