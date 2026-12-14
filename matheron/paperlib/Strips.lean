import Tails

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron.Tails
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ ν : Measure (E × ℝ)}

/-- Normal and depth coordinates. Each positive measure is symmetrized
in the normal alone and may have infinite mass at large depths. -/
structure Strip (μ : Measure (E × ℝ)) : Prop where
  valid : ∀ᵐ p ∂μ, ‖p.1‖ = 1 ∧ 0 < p.2
  even : μ.map (fun p => (-p.1,p.2)) = μ
  bound : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ T : ℝ, 0 ≤ T → μ {p | p.2 < T} ≤ C * ENNReal.ofReal T

def project (p : E × ℝ) : E := p.2⁻¹ • p.1
def recover (x : E) := (‖x‖⁻¹ • x, ‖x‖⁻¹)
def window (v : E) := {p : E × ℝ | p.2 < |⟪p.1,v⟫|}

private theorem proj_mble : Measurable (project (E := E)) := by unfold project; fun_prop

theorem Strip.even_map (s : Strip μ) : (μ.map project).map Neg.neg = μ.map project := by
  have mir : Measurable (fun p : E × ℝ => (-p.1,p.2)) := by fun_prop
  rw [Measure.map_map measurable_neg proj_mble]
  conv_rhs => rw [← s.even, Measure.map_map proj_mble mir]
  congr 1
  funext p
  simp [project]

theorem Strip.recover_map (s : Strip μ) :
    ((μ.map project).restrict {0}ᶜ).map recover = μ := by
  have size (p : E × ℝ) (hp : ‖p.1‖ = 1 ∧ 0 < p.2) : ‖project p‖ = p.2⁻¹ := by
    rw [project, norm_smul, hp.1, mul_one, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp.2)]
  have supp : ∀ᵐ u ∂μ.map project, u ∈ ({0} : Set E)ᶜ := by
    apply (ae_map_iff proj_mble.aemeasurable (measurableSet_singleton (0:E)).compl).mpr
    filter_upwards [s.valid] with p hp
    show project p ≠ 0
    exact norm_pos_iff.mp ((size p hp).symm ▸ inv_pos.mpr hp.2)
  rw [Measure.restrict_eq_self_of_ae_mem supp,
    Measure.map_map (show Measurable (recover (E := E)) by unfold recover; fun_prop) proj_mble]
  refine Eq.trans (Measure.map_congr ?_) Measure.map_id
  filter_upwards [s.valid] with p hp
  rw [Function.comp_apply, recover, size p hp, inv_inv, project, smul_inv_smul₀ hp.2.ne']
  rfl

theorem Strip.project_window (s : Strip μ) (v : E) (t : ℝ) (ht : 0 < t) :
    μ.map project {x | t < |⟪x,v⟫|} = μ (window (t⁻¹ • v)) := by
  have ms : MeasurableSet {x : E | t < |⟪x,v⟫|} :=
    (isOpen_lt continuous_const (continuous_id.inner continuous_const).abs).measurableSet
  rw [Measure.map_apply proj_mble ms]
  apply measure_congr
  filter_upwards [s.valid] with p hp
  change t < |⟪p.2⁻¹ • p.1,v⟫| ↔ p.2 < |⟪p.1,t⁻¹ • v⟫|
  rw [real_inner_smul_left, real_inner_smul_right, abs_mul, abs_mul,
    abs_of_pos (inv_pos.mpr hp.2), abs_of_pos (inv_pos.mpr ht),
    lt_inv_mul_iff₀ hp.2, lt_inv_mul_iff₀ ht, mul_comm p.2]

theorem Strip.growth (s : Strip μ) : Growth (μ.map project) := by
  obtain ⟨C, fin, bd⟩ := s.bound
  intro v
  refine ⟨C * ENNReal.ofReal ‖v‖, ENNReal.mul_lt_top fin ENNReal.ofReal_lt_top, ?_⟩
  intro t ht
  rw [s.project_window v t ht]
  have sub : μ (window (t⁻¹ • v)) ≤ μ {p | p.2 < ‖v‖/t} := by
    apply measure_mono_ae
    filter_upwards [s.valid] with p hp
    intro hx
    have le := abs_real_inner_le_norm p.1 (t⁻¹ • v)
    rw [hp.1, one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht),
      ← div_eq_inv_mul] at le
    exact lt_of_lt_of_le hx le
  have nn := div_nonneg (norm_nonneg v) ht.le
  refine le_trans (mul_le_mul_of_nonneg_right (sub.trans (bd _ nn)) bot_le) ?_
  rw [mul_assoc, ← ENNReal.ofReal_mul nn, div_mul_cancel₀ _ ht.ne']

/-- The exit windows determine *all* even normal-depth integrals.
For signed vector fields one applies this separately to the two
positive parts of each symmetrized coordinate difference. -/
theorem Strip.ext [CompleteSpace E] (s : Strip μ) (r : Strip ν)
    (exit : ∀ v : E, μ (window v) = ν (window v)) : μ = ν := by
  have tails : EqualTails (μ.map project) (ν.map project) := by
    intro v t ht
    rw [s.project_window v t ht, r.project_window v t ht, exit]
  exact s.recover_map.symm.trans ((congrArg (Measure.map recover)
    (tails.off_zero s.growth r.growth s.even_map r.even_map)).trans r.recover_map)

end Matheron.Tails
