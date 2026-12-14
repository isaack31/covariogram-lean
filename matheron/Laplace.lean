import Transforms
open Filter MeasureTheory Set Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K : Set E}

/-! The Laplace principle for Lebesgue measure on a convex body.
A fixed open cap suffices for the lower bound in each direction. -/

private theorem Body.exp_integrable (hK : Body K) (u : E) :
    IntegrableOn (fun x => Real.exp ⟪u, x⟫) K volume :=
  (Real.continuous_exp.comp (innerSL ℝ u).continuous).continuousOn.integrableOn_compact
    hK.compact

private theorem Body.real_volume_pos (hK : Body K) : 0 < volume.real K :=
  ENNReal.toReal_pos ((isOpen_interior.measure_pos volume hK.full).trans_le
    (measure_mono interior_subset)).ne' hK.compact.measure_lt_top.ne

theorem Body.laplace_lower (hK : Body K) (u : E) (s : ℝ) (hs : s < hK.support 0 u) :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, 0 ≤ t → a * Real.exp (t * s) ≤ laplace K (t • u) := by
  let V := interior K ∩ {x | s < ⟪u, x⟫}
  have vo : IsOpen V := isOpen_interior.inter
    (isOpen_lt continuous_const (innerSL ℝ u).continuous)
  have vs : V ⊆ K := fun _ hx => interior_subset hx.1
  have vn : V.Nonempty := by
    by_contra hn
    have sub : interior K ⊆ {x | ⟪u, x⟫ ≤ s} := by
      intro x hx
      change ⟪u, x⟫ ≤ s
      exact le_of_not_gt fun h => hn ⟨x, hx, h⟩
    have h := closure_minimal sub (isClosed_le (innerSL ℝ u).continuous continuous_const)
    rw [hK.convex.closure_interior_eq_closure_of_nonempty_interior hK.full,
      hK.compact.isClosed.closure_eq] at h
    obtain ⟨x, hx, ex, _⟩ := hK.max_support 0 u
    rw [sub_zero] at ex
    exact hs.not_ge (ex.trans_le (h hx))
  have vf : volume V ≠ ⊤ := (measure_mono vs |>.trans_lt hK.compact.measure_lt_top).ne
  refine ⟨volume.real V, ENNReal.toReal_pos (vo.measure_pos volume vn).ne' vf, ?_⟩
  intro t ht
  have hi := hK.exp_integrable (t • u)
  calc
    _ = ∫ _ in V, Real.exp (t * s) := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in V, Real.exp ⟪t • u, x⟫ := by
      apply setIntegral_mono_on (integrableOn_const vf) (hi.mono_set vs) vo.measurableSet
      intro x hx
      rw [real_inner_smul_left]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hx.2) ht)
    _ ≤ laplace K (t • u) := setIntegral_mono_set hi
      (Eventually.of_forall fun _ => (Real.exp_pos _).le) (Eventually.of_forall vs)

theorem Body.laplace_pos (hK : Body K) (u : E) : 0 < laplace K u := by
  obtain ⟨a, ha, lb⟩ := hK.laplace_lower u (hK.support 0 u - 1) (by linarith)
  simpa only [one_smul] using (mul_pos ha (Real.exp_pos _)).trans_le (lb 1 zero_le_one)

theorem Body.laplace_upper (hK : Body K) (u : E) (t : ℝ) (ht : 0 ≤ t) :
    laplace K (t • u) ≤ volume.real K * Real.exp (t * hK.support 0 u) := by
  rw [← smul_eq_mul, ← setIntegral_const]
  apply setIntegral_mono_on (hK.exp_integrable _) (integrableOn_const hK.compact.measure_lt_top.ne)
    hK.compact.measurableSet
  intro x hx
  have h := hK.le_support 0 u hx
  rw [sub_zero] at h
  rw [real_inner_smul_left]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht)

/-- The logarithmic growth of the real transform recovers the support
at the original centre, for arbitrary directions and real scales. -/
theorem Body.laplace_limit (hK : Body K) (u : E) :
    Tendsto (fun t : ℝ => Real.log (laplace K (t • u)) / t) atTop (𝓝 (hK.support 0 u)) := by
  have aux (a s : ℝ) (ha : 0 < a) :
      Tendsto (fun t : ℝ => Real.log (a * Real.exp (t * s)) / t) atTop (𝓝 s) := by
    have lim : Tendsto (fun t : ℝ => Real.log a / t + s) atTop (𝓝 s) := by
      simpa using ((tendsto_const_nhds (x := Real.log a)).div_atTop
        (tendsto_id (α := ℝ))).add_const s
    apply lim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp, add_div,
      mul_div_cancel_left₀ _ ht.ne']
  apply tendsto_order.mpr
  constructor
  · intro r hr
    obtain ⟨s, rs, hs⟩ := exists_between hr
    obtain ⟨a, ha, low⟩ := hK.laplace_lower u s hs
    filter_upwards [(aux a s ha).eventually (lt_mem_nhds rs), eventually_gt_atTop (0 : ℝ)]
      with t hr' ht
    exact hr'.trans_le (div_le_div_of_nonneg_right
      (Real.log_le_log (mul_pos ha (Real.exp_pos _)) (low t ht.le)) ht.le)
  · intro r hr
    filter_upwards [(aux _ _ hK.real_volume_pos).eventually (gt_mem_nhds hr),
      eventually_gt_atTop (0 : ℝ)] with t hr' ht
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (Real.log_le_log (hK.laplace_pos _) (hK.laplace_upper u t ht.le)) ht.le) hr'

end Matheron
