import TraceTriple
import CommonLeading

/-! A probability supported on the four edges of a unit square cannot
share a zero with its area transform on every complexified real line.
The proof chooses no continuous branch of zeros. -/
open Set Filter Metric MeasureTheory
noncomputable section
namespace Matheron.Boundary

private theorem discrete_zeros {f : ℂ → ℂ} (an : AnalyticOnNhd ℂ f univ)
    (nz : ∃ z, f z ≠ 0) : {z | f z = 0}.Countable := by
  obtain ⟨z,hz⟩ := nz
  rcases an.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h | h
  · exact (hz (h (mem_univ z))).elim
  have hc : {w | f w = 0}ᶜ ∈ Filter.codiscrete ℂ := h
  exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    (compl_mem_codiscrete_iff.mp hc).2

def periods := {a : ℂ | a ≠ 0 ∧ Complex.exp a = 1}

private theorem periods_countable : periods.Countable := by
  have an : AnalyticOnNhd ℂ (fun z => Complex.exp z - 1) univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr (by fun_prop)
  refine (discrete_zeros an ⟨(Real.pi:ℂ)*Complex.I,by rw [Complex.exp_pi_mul_I]; norm_num⟩).mono ?_
  exact fun _ h => sub_eq_zero.mpr h.2

private theorem compact_line {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    {x y : Z → ℂ} (cx : Continuous x) (cy : Continuous y) :
    AnalyticOnNhd ℂ (fun z : ℂ => ∫ p, Complex.exp (x p + z*y p) ∂μ) univ := by
  apply Complex.analyticOnNhd_univ_iff_differentiable.mpr
  intro s
  let F (z : ℂ) (p : Z) := Complex.exp (x p + z*y p)
  let D (z : ℂ) (p : Z) := F z p * y p
  have cf (z) : Continuous (F z) := (cx.add (continuous_const.mul cy)).cexp
  have cd : Continuous (fun p : ℂ × Z => D p.1 p.2) :=
    ((cx.comp continuous_snd).add (continuous_fst.mul (cy.comp continuous_snd))).cexp.mul
      (cy.comp continuous_snd)
  obtain ⟨R,b⟩ := ((isCompact_closedBall s 1).prod (isCompact_univ (X := Z))).exists_bound_of_continuousOn
    (f := fun p : ℂ × Z => D p.1 p.2) cd.continuousOn
  have bd : ∀ᵐ p ∂μ, ∀ z ∈ closedBall s 1, ‖D z p‖ ≤ R :=
    .of_forall fun p z hz => b (z,p) ⟨hz,mem_univ _⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (closedBall_mem_nhds s zero_lt_one) (.of_forall fun z => (cf z).aestronglyMeasurable)
    ((cf s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((cf s).mul cy).aestronglyMeasurable bd (integrable_const R) ?_).2.differentiableAt
  filter_upwards with p z _
  simpa only [one_mul] using! (((hasDerivAt_id' z).mul_const (y p)).const_add (x p)).cexp

/-- One axial zero and a period where the other marginal differs from
one suffice to rule out complete lines in the grid of zeros. -/
theorem countable_grid_slopes_of_ne_one {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {x y : Z → ℂ} (cx : Continuous x) (cy : Continuous y)
    (edge : ∀ p, x p = 0 ∨ x p = 1 ∨ y p = 0 ∨ y p = 1)
    (F : ℂ → ℂ → ℂ) (rep : ∀ a b, F a b = ∫ p, Complex.exp (a*x p + b*y p) ∂μ)
    (hx : ∃ a ∈ periods, F a 0 = 0) (hy : ∃ b ∈ periods, F 0 b ≠ 1) :
    {r : ℝ | ∃ z : ℂ, z ≠ 0 ∧ F z (z*r) = 0 ∧ (z ∈ periods ∨ z*r ∈ periods)}.Countable := by
  have both (a) (ha : a ∈ periods) (b) (hb : b ∈ periods)
      (h : F a 0 = 0) (k : F 0 b ≠ 1) : F a b ≠ 0 := by
    let X p := Complex.exp (a*x p)
    let Y p := Complex.exp (b*y p)
    have cover (p) : X p = 1 ∨ Y p = 1 := by
      rcases edge p with e|e|e|e <;> simp [X,Y,e,ha.2,hb.2]
    have int {f : Z → ℂ} (cf : Continuous f) : Integrable f μ :=
      cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
    have cX : Continuous X := (continuous_const.mul cx).cexp
    have cY : Continuous Y := (continuous_const.mul cy).cexp
    have balance : (∫ p, X p * Y p + 1 ∂μ) = ∫ p, X p + Y p ∂μ := by
      apply integral_congr_ae
      filter_upwards with p
      rcases cover p with e|e <;> simp [e,add_comm]
    have ixy : Integrable (fun p => X p * Y p) μ := int (cX.mul cY)
    rw [integral_add ixy (integrable_const _),
      integral_add (int cX) (int cY)] at balance
    intro hz
    apply k
    simp only [rep,zero_mul,add_zero,zero_add,Complex.exp_add] at h hz ⊢
    simpa [X,Y,h,hz] using balance.symm
  obtain ⟨a,ha,za⟩ := hx
  obtain ⟨b,hb,zb⟩ := hy
  have row (v) (hv : v ∈ periods) : {w | F v w = 0}.Countable := by
    apply discrete_zeros (f := F v)
    · rw [show F v = fun b => ∫ p, Complex.exp (v*x p + b*y p) ∂μ from funext (rep v)]
      exact compact_line (continuous_const.mul cx) cy
    by_cases h : F v 0 = 0
    · exact ⟨b,both v hv b hb h zb⟩
    exact ⟨0,h⟩
  have col (w) (hw : w ∈ periods) : {v | F v w = 0}.Countable := by
    apply discrete_zeros (f := fun v => F v w)
    · simp_rw [rep,add_comm _ (w * _)]
      exact compact_line (continuous_const.mul cy) cx
    by_cases h : F 0 w = 0
    · exact ⟨a,both a ha w hw za (h.trans_ne zero_ne_one)⟩
    exact ⟨0,h⟩
  have left := periods_countable.biUnion fun v hv =>
    (row v hv).image (fun w : ℂ => (w/v).re)
  have right := periods_countable.biUnion fun w hw =>
    (col w hw).image (fun v : ℂ => (w/v).re)
  apply (left.union right).mono
  rintro r ⟨z,hz,zero,ax|ay⟩
  · exact Or.inl (mem_iUnion₂.mpr ⟨z,ax,z*r,zero,by simp [hz]⟩)
  · exact Or.inr (mem_iUnion₂.mpr ⟨z*r,ay,z,zero,by simp [hz]⟩)

theorem countable_grid_slopes {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {x y : Z → ℂ} (cx : Continuous x) (cy : Continuous y)
    (edge : ∀ p, x p = 0 ∨ x p = 1 ∨ y p = 0 ∨ y p = 1)
    (F : ℂ → ℂ → ℂ) (rep : ∀ a b, F a b = ∫ p, Complex.exp (a*x p + b*y p) ∂μ)
    (hx : ∃ a ∈ periods, F a 0 = 0) (hy : ∃ b ∈ periods, F 0 b = 0) :
    {r : ℝ | ∃ z : ℂ, z ≠ 0 ∧ F z (z*r) = 0 ∧ (z ∈ periods ∨ z*r ∈ periods)}.Countable := by
  obtain ⟨b,hb,h⟩ := hy
  exact countable_grid_slopes_of_ne_one (μ := μ) cx cy edge F rep hx ⟨b,hb,h.trans_ne zero_ne_one⟩

end Matheron.Boundary
