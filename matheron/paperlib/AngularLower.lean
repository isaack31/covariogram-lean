import DensePatch
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! A bounded angular coordinate which dominates distance supplies a
uniform linear lower mass on a compact subset of positive mass. -/
open Set MeasureTheory Metric
open scoped ENNReal
noncomputable section
namespace Matheron.Contact.Facet

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {S : Set X}

theorem angular_lower (k : IsCompact S) (pos : μ S ≠ 0) (x : X → ℝ)
    (bnd : ∀ u ∈ S, |x u| ≤ 1) (chart : ∀ u ∈ S, ∀ v ∈ S, dist u v ≤ |x u - x v|) :
    ∃ (F : Set X) (c : ℝ), F ⊆ S ∧ IsCompact F ∧ μ F ≠ 0 ∧ 0 < c ∧
      ∀ u ∈ F, ∀ r : ℝ, 0 < r → r < 1 → c*r ≤ μ.real (ball u r) := by
  let c := μ.real S / 32
  have ps : 0 < μ.real S := ENNReal.toReal_pos pos (measure_ne_top _ _)
  have pc : 0 < c := by unfold c; positivity
  let A := {a : X × ℝ | a.1 ∈ S ∧ 0 < a.2 ∧ a.2 < 1 ∧ μ.real (ball a.1 a.2) < c*a.2}
  let I (a : X × ℝ) := closedBall (x a.1) (a.2/8)
  let B (a : X × ℝ) := ball a.1 a.2
  obtain ⟨U,sub,disj,cover⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    A (fun a => x a.1) (fun a => a.2/8) 1
    (fun a ha => by linarith [(show a.2 < 1 from ha.2.2.1)]) 4 (by norm_num)
  have count := disj.countable_of_nonempty_interior (fun a ha =>
    ⟨x a.1,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ (div_pos (sub ha).2.1
      (by norm_num : (0:ℝ) < 8)))⟩)
  have small : (⋃ a ∈ U, I a) ⊆ closedBall (0:ℝ) 2 := by
    intro w hw
    obtain ⟨a,ha,hit⟩ := mem_iUnion₂.mp hw
    have d := mem_closedBall.mp hit
    have l : dist (x a.1) 0 ≤ 1 := by rw [Real.dist_eq,sub_zero]; exact bnd _ (sub ha).1
    exact mem_closedBall.mpr ((dist_triangle _ (x a.1) _).trans (by
      linarith [(show a.2 < 1 from (sub ha).2.2.1)]))
  let V := ⋃ a ∈ U, B a
  have cost : μ V ≤ ENNReal.ofReal (16*c) := by
    calc
      _ ≤ ∑' a : U, μ (B a) := measure_biUnion_le μ count B
      _ ≤ ∑' a : U, ENNReal.ofReal (4*c) * volume (I a) := by
        apply tsum_le_tsum
        intro a
        have h := ENNReal.ofReal_le_ofReal (sub a.property).2.2.2.le
        rw [ofReal_measureReal] at h
        refine h.trans ?_
        dsimp only [I]
        rw [Real.volume_closedBall,← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
      _ = ENNReal.ofReal (4*c) * volume (⋃ a ∈ U, I a) := by
        rw [ENNReal.tsum_mul_left,measure_biUnion count disj
          (fun _ _ => isClosed_closedBall.measurableSet)]
      _ ≤ ENNReal.ofReal (4*c) * volume (closedBall (0:ℝ) 2) :=
        mul_le_mul_right (measure_mono small) _
      _ = _ := by
        rw [Real.volume_closedBall,← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  have op : IsOpen V := isOpen_biUnion (fun _ _ => isOpen_ball)
  have nz : μ (S \ V) ≠ 0 := by
    intro z
    have m : μ S ≤ μ V := by
      have e := measure_inter_add_sdiff (μ := μ) S op.measurableSet
      rw [z,add_zero] at e
      exact e.ge.trans (measure_mono inter_subset_right)
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (m.trans cost)
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    change μ.real S ≤ 16*c at h
    unfold c at h
    linarith
  refine ⟨S \ V,c,sdiff_subset,k.diff op,nz,pc,?_⟩
  intro u hu r pr sr
  by_contra! h
  obtain ⟨a,ha,incl⟩ := cover (u,r) ⟨hu.1,pr,sr,h⟩
  have d : dist (x u) (x a.1) ≤ 4 * (a.2/8) :=
    mem_closedBall.mp (incl (mem_closedBall_self (by dsimp; positivity)))
  rw [Real.dist_eq] at d
  apply hu.2
  exact mem_iUnion₂.mpr ⟨a,ha,mem_ball.mpr ((chart _ hu.1 _ (sub ha).1).trans_lt
    (by linarith [(show 0 < a.2 from (sub ha).2.1)]))⟩

end Matheron.Contact.Facet
