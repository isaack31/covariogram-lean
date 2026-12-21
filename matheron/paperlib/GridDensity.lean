import UnitRotation
import Mathlib.Topology.Algebra.Module.Cardinality

/-! Directions hitting a positive integer level form a countable
subset of the support sphere. Every relatively open patch contains a
direction missing all these levels, simultaneously. -/
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Matheron.DoubleTilt

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {h : Seminorm ℝ E} {Λ : Set E}

theorem countable_levels (gap : ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → 1 ≤ h (x-y)) :
    {w | ∃ n : ℕ, 0 < n ∧ (n:ℝ) • w ∈ Λ}.Countable := by
  have disc : IsDiscrete Λ := by
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro x hx
    refine ⟨{y | h (x-y) < 1},
      isOpen_lt (h.continuous_of_finiteDimensional.comp (continuous_const.sub continuous_id))
        continuous_const,?_⟩
    ext y
    refine ⟨fun hy => mem_singleton_iff.mpr (by
      by_contra ne
      exact (gap _ hx _ hy.2 (Ne.symm ne)).not_gt hy.1),?_⟩
    rintro rfl
    exact ⟨by simp,hx⟩
  have few := (HereditarilyLindelofSpace.isLindelof Λ).countable_of_isDiscrete disc
  have per (n : ℕ) : {w : E | 0 < n ∧ (n:ℝ) • w ∈ Λ}.Countable := by
    by_cases pn : 0 < n
    · exact (few.preimage (smul_right_injective E (Nat.cast_pos.mpr pn : (0:ℝ) < n).ne')).mono
        (fun _ hw => hw.2)
    simp [pn]
  exact (countable_iUnion per).mono fun _ ⟨n,ok⟩ => mem_iUnion.mpr ⟨n,ok⟩

theorem frequent_free_level (dim : 1 < Module.rank ℝ E) (pos : ∀ x, x ≠ 0 → 0 < h x)
    (gap : ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → 1 ≤ h (x-y)) {x : E} (hx : h x = 1) :
    ∃ᶠ w in 𝓝 x, h w = 1 ∧ ∀ n : ℕ, 0 < n → (n:ℝ) • w ∉ Λ := by
  have con := (PhaseSphere.unit_sphere pos dim).2
  have ne : -x ≠ x := by
    intro eq
    have zero : (2:ℝ) • x = 0 := by rw [two_smul,← neg_eq_iff_add_eq_zero]; exact eq
    have nz : x ≠ 0 := by rintro rfl; simp at hx
    exact (smul_ne_zero (by norm_num : (2:ℝ) ≠ 0) nz) zero
  intro stop
  obtain ⟨δ,pδ,fail⟩ := Metric.eventually_nhds_iff.mp stop
  let f (z : E) := dist z x
  have pd : 0 < f (-x) := dist_pos.mpr ne
  obtain ⟨r,hr,pr,lr⟩ := (((countable_levels gap).image f).dense_compl ℝ).exists_between
    (lt_min pδ pd)
  have image := con.intermediate_value (a := x) (b := -x) hx
    (show h (-x) = 1 by rw [map_neg_eq_map,hx])
    (show ContinuousOn f _ from (continuous_id.dist continuous_const).continuousOn)
  obtain ⟨w,unit,eq⟩ := image (show r ∈ Icc (f x) (f (-x)) from
    ⟨by simpa [f] using pr.le,(lt_min_iff.mp lr).2.le⟩)
  exact fail (show dist w x < δ from eq.trans_lt (lt_min_iff.mp lr).1)
    ⟨unit,fun n pn hit => hr ⟨w,⟨n,pn,hit⟩,eq⟩⟩

end Matheron.DoubleTilt
