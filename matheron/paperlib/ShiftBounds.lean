import ShiftDistance

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}
    {A B : C(E, ℝ)} {p q : E → E → ℝ}

def increment (p : E → E → ℝ) (v : E) (t : ℝ) (x : E) := t⁻¹ * (p (t • v) x - 1)

theorem ShiftFamily.increment_mem (hK : Body K) (h : ShiftFamily K A B p) (v : E) (t : ℝ) :
    MemLp (increment p v t) 2 (volume.restrict K) := by
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.compact.measure_lt_top.ne
  exact ((h.memLp (t • v)).sub (memLp_const (1:ℝ))).const_mul t⁻¹

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem tilt_bound (hL : Body L) (v : E) :
    ∃ D : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ y ∈ L, ‖increment Tilt v t y‖ ≤ D := by
  obtain ⟨R,hr⟩ := hL.compact.exists_bound_of_continuousOn (innerSL ℝ v).continuous.continuousOn
  let D := 2 * |R|
  refine ⟨D, ?_⟩
  have htend : Tendsto (fun t : ℝ => t * |R|) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (show Tendsto (fun t : ℝ => t * |R|) (𝓝 0) (𝓝 (0 * |R|)) from
        (continuous_id.mul continuous_const).tendsto 0) (s := Ioi 0))
  filter_upwards [self_mem_nhdsWithin, htend.eventually (gt_mem_nhds zero_lt_one)] with t ht he
  change 0 < t at ht
  intro y hy
  have ht' : |⟪t • v,y⟫| ≤ t * |R| := by
    rw [real_inner_smul_left,abs_mul,abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left ((hr y hy).trans (le_abs_self R)) ht.le
  rw [increment, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr ht), inv_mul_le_iff₀ ht]
  exact (Real.abs_exp_sub_one_le (ht'.trans (le_of_lt he))).trans
    ((mul_le_mul_of_nonneg_left ht' (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by unfold D;ring))

theorem ShiftFamily.increment_bound (hK : Body K) (hL : Body L)
    (h : ShiftFamily K A B p) (g : ShiftFamily L A (reflect B) q)
    (wgt : WeightIdentity K L p q) (v : E) :
    ∃ C : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0,
      ‖(h.increment_mem hK v t).toLp _‖ ≤ C := by
  obtain ⟨D,bd⟩ := tilt_bound hL v
  refine ⟨Real.sqrt (volume.real L * D^2), ?_⟩
  filter_upwards [bd] with t ht
  let hp := h.increment_mem hK v t
  apply Real.le_sqrt_of_sq_le
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  calc
    _ = t⁻¹ ^ 2 * ∫ x in K, (p (t • v) x - 1)^2 := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hp.coeFn_toLp] with x hx
      rw [Real.inner_apply,hx,increment]
      ring
    _ = ∫ y in L, t⁻¹ ^ 2 * (Tilt (t • v) y - 1)^2 := by
      rw [h.distance hK hL g wgt, integral_const_mul]
    _ ≤ ∫ _y in L, D^2 := by
      have m := tilt_memLp hL (t • v)
      let : IsFiniteMeasure (volume.restrict L) := isFiniteMeasure_restrict.mpr hL.compact.measure_lt_top.ne
      have a := m.sub (memLp_const (1:ℝ))
      have i : IntegrableOn (fun y => (Tilt (t • v) y - 1)^2) L volume :=
        (memLp_two_iff_integrable_sq a.aestronglyMeasurable).mp a
      apply setIntegral_mono_on (i.const_mul _) (integrable_const _) hL.compact.measurableSet
      intro y hy
      rw [← mul_pow]
      exact (sq_le_sq.mpr ((ht y hy).trans (le_abs_self D)))
    _ = _ := by rw [setIntegral_const, smul_eq_mul]

end Matheron
