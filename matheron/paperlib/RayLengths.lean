import CenteredSublevels

/-! Continuity at the minimum follows from the sublevel test itself.
Steeper supports imply sublinear growth of the two lengths. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact
open MeasureTheory Real Jumps

namespace SupportedPhase
variable (p : SupportedPhase) {t σ x y r s : ℝ}

theorem reach_continuous (cl : p.ClosedCuts) (sg : |σ| = 1) (t : ℝ) :
    Continuous (p.reach t σ) := by
  have inv {u r : ℝ} (h : 0 ≤ u) :
      u ≤ p.reach t σ r ↔ u ∈ p.ray t σ (max 0 r) := by
    have e : p.reach t σ (max 0 r) = p.reach t σ r := by simp [reach]
    rw [← e]
    exact p.reach_iff cl sg t (le_max_left _ _) h
  apply continuous_iff_continuousAt.mpr
  intro r
  rcases le_or_gt r 0 with h|h
  · have eq : p.reach t σ r = p.reach t σ 0 := by simp [reach,max_eq_left h]
    refine tendsto_order.mpr ⟨fun l hl => ?_,fun u hu => ?_⟩
    · refine Eventually.of_forall fun s => hl.trans_le ?_
      apply (p.greatest cl sg t s).2
      have g := (p.greatest cl sg t r).1
      rw [max_eq_left h] at g
      exact ⟨g.1,g.2.1,g.2.2.trans (le_max_left _ _)⟩
    · rw [eq] at hu
      have up := (p.reach_mem cl sg t (le_refl 0)).1.trans hu.le
      by_cases hj : p.atSlope t + σ*u ∈ p.domain
      · have hp : 0 < p.centered t (σ*u) := lt_of_not_ge fun he =>
          hu.not_ge ((p.reach_iff cl sg t le_rfl up).mpr ⟨up,hj,he⟩)
        filter_upwards [gt_mem_nhds (h.trans_lt hp)] with s hs
        exact lt_of_not_ge fun hru => (max_lt hp hs).not_ge ((inv up).mp hru).2.2
      · exact Eventually.of_forall fun s => lt_of_not_ge fun hru => hj ((inv up).mp hru).2.1
  · have cc := (p.reach_concave cl sg t).subset Ioi_subset_Ici_self (convex_Ioi _)
    exact (cc.continuousOn isOpen_Ioi).continuousAt (Ioi_mem_nhds h)

theorem grid_large : Tendsto grid atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : 0 < 2*π)

theorem reach_sublinear (cl : p.ClosedCuts) (sg : |σ| = 1) (t : ℝ) :
    Tendsto (fun n => (p.reach t σ (grid n) - p.reach t σ 0) / grid n) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩
  · exact Eventually.of_forall fun n => ha.trans_le (div_nonneg (sub_nonneg.mpr
      (p.reach_mono cl sg t (grid_nn _))) (grid_nn _))
  obtain ⟨K,bound⟩ := p.ray_bound sg t (2/b)
  filter_upwards [grid_large.eventually (eventually_gt_atTop K),
    grid_large.eventually (eventually_gt_atTop 0)] with n hn h
  have m : (2/b)*p.reach t σ (grid n) < 2*grid n :=
    (bound (p.reach_mem cl sg t (grid_nn n))).trans_lt (by linarith)
  rw [div_mul_eq_mul_div,div_lt_iff₀ hb] at m
  rw [div_lt_iff₀ h]
  linarith only [m,(p.reach_mem cl sg t (le_refl 0)).1]

def half (cl : p.ClosedCuts) (sg : |σ| = 1) (t : ℝ) : Half (p.centered t) where
  σ := σ
  sign := sg
  D := p.reach t σ
  base := (p.reach_mem cl sg t (le_refl 0)).1
  cont := p.reach_continuous cl sg t
  mono := p.reach_mono cl sg t
  concave := p.reach_concave cl sg t
  sublinear := p.reach_sublinear cl sg t
  nonneg := by
    intro T hT u hu
    have h := (p.reach_iff cl sg t hT hu.1).mp hu.2
    unfold centered
    linarith only [p.support t _ h.2.1]
  sublevel := by
    intro T hT u hu r hr
    rw [p.reach_iff cl sg t hr hu.1]
    have h := (p.reach_iff cl sg t hT hu.1).mp hu.2
    exact ⟨fun le => ⟨hu.1,h.2.1,le⟩,fun mem => mem.2.2⟩

theorem reach_positive (cl : p.ClosedCuts) (sg : |σ| = 1) (t : ℝ) (hx : 0 < x)
    (mem : p.atSlope t + σ*x ∈ p.domain) : 0 < p.reach t σ (grid 1) := by
  let z := p.centered t (σ*x)
  have nn : 0 ≤ z := by unfold z centered; linarith only [p.support t _ mem]
  have pos := hx.trans_le ((p.reach_iff cl sg t nn hx.le).mpr ⟨hx.le,mem,le_rfl⟩)
  rcases le_or_gt z (grid 1) with le|gt
  · exact pos.trans_le (p.reach_mono cl sg t le)
  have hp : 0 < grid 1 := by simpa using grid_mono (Nat.zero_lt_one)
  have e := (p.reach_concave cl sg t).slope_anti_adjacent
    (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr nn) hp gt
  by_contra! h
  have m := (p.reach_mem cl sg t (le_refl 0)).1
  exact (div_pos (sub_pos.mpr (h.trans_lt pos)) (sub_pos.mpr gt)).not_ge
    (e.trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h.trans m))
      (sub_nonneg.mpr hp.le)))

end SupportedPhase

end Matheron.Contact
