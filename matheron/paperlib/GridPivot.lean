import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp

/-! A nonzero family has only finitely many identically vanishing
diagonals. Two transverse slices control small and large slopes. -/
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Matheron.Boundary

structure GridEntire (F : ℂ → ℂ → ℂ) : Prop where
  row : ∀ t, Differentiable ℂ (fun z => F z t)
  col : ∀ z, Differentiable ℂ (F z)
  diag : ∀ c, Differentiable ℂ (fun t => F (c*t) t)

variable {Z : ℂ → ℂ} {F G : ℂ → ℂ → ℂ}

private theorem finite_disk (an : Differentiable ℂ Z) (nz : ∃ t, Z t ≠ 0) (R : ℝ) :
    {z | Z z = 0 ∧ ‖z‖ ≤ R}.Finite := by
  obtain ⟨x,hx⟩ := nz
  have hol : AnalyticOnNhd ℂ Z univ := fun z _ => an.analyticAt z
  have co := hol.preimage_zero_mem_codiscrete hx
  have fin := (isCompact_closedBall (0:ℂ) R).finite_sdiff_of_mem_codiscreteWithin
    (codiscreteWithin_mono (subset_univ _) co)
  refine fin.subset fun z hz => ⟨mem_closedBall_zero_iff.mpr hz.2,?_⟩
  simp [hz.1]

theorem grid_countable (an : Differentiable ℂ Z) (nz : ∃ t, Z t ≠ 0) :
    {z | Z z = 0}.Countable := by
  obtain ⟨x,hx⟩ := nz
  have hol : AnalyticOnNhd ℂ Z univ := fun z _ => an.analyticAt z
  have co : {z | Z z = 0}ᶜ ∈ codiscrete ℂ := hol.preimage_zero_mem_codiscrete hx
  exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    (compl_mem_codiscrete_iff.mp co).2

private theorem nonzero_off_origin (an : Differentiable ℂ Z) {x : ℂ} (nz : Z x ≠ 0) :
    ∃ u : ℂ, u ≠ 0 ∧ Z u ≠ 0 := by
  by_contra! h
  have hol : AnalyticOnNhd ℂ Z univ := fun z _ => an.analyticAt z
  have eq := hol.eq_of_frequently_eq (analyticOnNhd_const (v := (0:ℂ))) (z₀ := 0)
    (Eventually.frequently (by
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact h u hu))
  exact nz (congrFun eq x)

theorem GridEntire.pivots (hf : GridEntire F) (nonzero : ¬ ∀ z t, F z t = 0) :
    {c | ∀ t, F (c*t) t = 0}.Finite := by
  push Not at nonzero
  obtain ⟨x,y,h⟩ := nonzero
  obtain ⟨z,pz,hz⟩ := nonzero_off_origin (hf.row y) h
  obtain ⟨t,nt,pt⟩ := nonzero_off_origin (hf.col z) hz
  have row : Differentiable ℂ (fun c => F (c*t) t) :=
    (hf.row t).comp (differentiable_id.mul (differentiable_const t))
  have small := finite_disk row ⟨z/t,by simpa only [div_mul_cancel₀ _ nt] using pt⟩ ‖z‖
  have large := finite_disk (hf.col z) ⟨t,pt⟩ 1
  apply (small.union (large.image (fun v => z/v))).subset
  intro c hc
  rcases le_or_gt ‖c‖ ‖z‖ with le|gt
  · exact .inl ⟨hc t,le⟩
  have pc := (norm_pos_iff.mp ((norm_nonneg _).trans_lt gt))
  right
  refine ⟨z/c,⟨?_,?_⟩,?_⟩
  · simpa only [mul_div_cancel₀ _ pc] using hc (z/c)
  · rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr pc)).mpr gt.le
  · field_simp

def pivotAt (F G : ℂ → ℂ → ℂ) (c z t : ℂ) :=
  F (c*t) t * G z t - G (c*t) t * F z t

theorem GridEntire.pivot (hf : GridEntire F) (hg : GridEntire G) (c : ℂ) :
    GridEntire (pivotAt F G c) := by
  constructor
  · intro t
    exact (differentiable_const _).mul (hg.row t) |>.sub
      ((differentiable_const _).mul (hf.row t))
  · intro z
    exact ((hf.diag c).mul (hg.col z)).sub ((hg.diag c).mul (hf.col z))
  · intro d
    exact ((hf.diag c).mul (hg.diag d)).sub ((hg.diag c).mul (hf.diag d))

end Matheron.Boundary
