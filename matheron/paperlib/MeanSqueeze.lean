import RowMeans

/-! No change in the averaging sequence is needed to pass from
the product estimate to the two individual support functions. -/
open Filter
open scoped Topology
noncomputable section
namespace Matheron.Boundary
variable {k : ℕ → ℕ} {F G : ℝ → ℂ} {a b : ℝ}

private theorem upper_sum (hk : StrictMono k) (nf : ∀ᶠ t : ℝ in atTop, F t ≠ 0)
    (ng : ∀ᶠ t : ℝ in atTop, G t ≠ 0) {c D : ℝ}
    (upper : ∀ t : ℝ, 0 < t → ‖F t‖ * ‖G t‖ ≤ Real.exp (c*t) * D) {r : ℝ} (lt : c < r) :
    ∀ᶠ n in atTop, rayMean k F n + rayMean k G n < r := by
  let s := Scales.grid ∘ k
  have esc : Scales.Escapes s := Scales.grid_escapes.comp hk
  have loss : Tendsto (fun n => (s n).avg (fun t => Real.log D / t)) atTop (𝓝 0) :=
    esc.limit (tendsto_id.const_div_atTop _)
  obtain ⟨R,hR⟩ := eventually_atTop.1 (nf.and ng)
  filter_upwards [esc R,loss.eventually (gt_mem_nhds (sub_pos.mpr lt))] with n hn small
  refine lt_of_le_of_lt (b := c + (s n).avg (fun t => Real.log D / t)) ?_
    (by change (s n).avg _ < r-c at small; linarith only [small])
  unfold rayMean
  change (s n).avg _ + (s n).avg _ ≤ _
  rw [← Scales.add,← (s n).const c,← Scales.add]
  apply Scales.mono
  intro i hi
  obtain ⟨fi,gi⟩ := hR _ (hn i hi)
  have pos := mul_pos (norm_pos_iff.mpr fi) (norm_pos_iff.mpr gi)
  have h := upper _ ((s n).pos i)
  have pd := pos_of_mul_pos_right (pos.trans_le h) (Real.exp_pos _).le
  have le := Real.log_le_log pos h
  rw [Real.log_mul (norm_ne_zero_iff.mpr fi) (norm_ne_zero_iff.mpr gi),
    Real.log_mul (Real.exp_pos _).ne' pd.ne',Real.log_exp] at le
  rw [← add_div,div_le_iff₀ ((s n).pos i),add_mul,div_mul_cancel₀ _ ((s n).pos i).ne']
  exact le

/-- A common sequence of lower bounds and an upper bound on the product
pin down the separate limits. -/
theorem lowerMean.paired (hk : StrictMono k) (hf : lowerMean k F a) (hg : lowerMean k G b)
    {D : ℝ} (upper : ∀ c > a+b, ∀ t : ℝ, 0 < t → ‖F t‖ * ‖G t‖ ≤ Real.exp (c*t) * D) :
    Tendsto (rayMean k F) atTop (𝓝 a) ∧ Tendsto (rayMean k G) atTop (𝓝 b) := by
  have close (ε : ℝ) (pe : 0 < ε) : ∀ᶠ n in atTop,
      (a-ε ≤ rayMean k F n ∧ rayMean k F n < a+ε) ∧
      (b-ε ≤ rayMean k G n ∧ rayMean k G n < b+ε) := by
    have hi := upper_sum hk hf.1 hg.1
      (upper (a+b+ε/4) (by linarith)) (r := a+b+ε/2) (by linarith)
    filter_upwards [hi,hf.2 (a-ε/2) (by linarith),hg.2 (b-ε/2) (by linarith)] with n h l r
    constructor <;> constructor <;> linarith
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε pe
    filter_upwards [close (ε/2) (half_pos pe)] with n h
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [h.1.1,h.1.2]
  · apply Metric.tendsto_nhds.mpr
    intro ε pe
    filter_upwards [close (ε/2) (half_pos pe)] with n h
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [h.2.1,h.2.2]

end Matheron.Boundary
