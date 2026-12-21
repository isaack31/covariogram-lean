import PeriodSlices
import LadderIntegrals

/-! The half-length D records the last point in each finite
sublevel interval. No condition on the equality set of the phase,
its slope jumps or its affine pieces is imposed. -/
open Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact.Jumps

open MeasureTheory Set Real

def grid (n : ℕ) : ℝ := n * (2 * π)

@[simp] theorem grid_zero : grid 0 = 0 := by simp [grid]

theorem grid_step (n : ℕ) : grid (n+1) = grid n + 2*π := by
  simp [grid,add_mul]

theorem grid_mono : StrictMono grid := strictMono_nat_of_lt_succ fun n => by
  rw [grid_step]
  linarith [pi_pos]

theorem grid_nn (n : ℕ) : 0 ≤ grid n := by unfold grid; positivity

structure Half (ψ : ℝ → ℝ) where
  σ : ℝ
  sign : |σ| = 1
  D : ℝ → ℝ
  base : 0 ≤ D 0
  cont : Continuous D
  mono : Monotone D
  concave : ConcaveOn ℝ (Ici 0) D
  sublinear : Tendsto (fun n => (D (grid n) - D 0) / grid n) atTop (𝓝 0)
  nonneg : ∀ T ≥ 0, ∀ u ∈ Icc 0 (D T), 0 ≤ ψ (σ * u)
  sublevel : ∀ T ≥ 0, ∀ u ∈ Icc 0 (D T), ∀ t ≥ 0, ψ (σ * u) ≤ t ↔ u ≤ D t

namespace Half
variable {ψ : ℝ → ℝ} (s : Half ψ)

def length (n : ℕ) := s.D (grid n)
def slope (n : ℕ) := (s.length (n+1) - s.length n) / (2*π)
def shift (n : ℕ) (t : ℝ) := s.D (grid n + t)

theorem len_nn (n : ℕ) : 0 ≤ s.length n := s.base.trans (s.mono (grid_nn n))

theorem len_mono : Monotone s.length := s.mono.comp grid_mono.monotone

theorem step (n : ℕ) : s.length (n+1) = s.length n + (grid (n+1) - grid n) * s.slope n := by
  rw [slope, grid_step, add_sub_cancel_left, mul_div_cancel₀ _ (by positivity)]
  ring

theorem slope_nn (n : ℕ) : 0 ≤ s.slope n :=
  div_nonneg (sub_nonneg.mpr (s.len_mono (Nat.le_succ n))) (by positivity)

theorem slope_mono : Antitone s.slope := by
  apply antitone_nat_of_succ_le
  intro n
  have h := s.concave.slope_anti_adjacent (mem_Ici.mpr (grid_nn n))
    (mem_Ici.mpr (grid_nn (n+2))) (grid_mono (Nat.lt_succ_self _))
    (grid_mono (Nat.lt_succ_self _))
  have g (i : ℕ) : grid (i+1) - grid i = 2*π := by rw [grid_step, add_sub_cancel_left]
  rw [g, g] at h
  exact h

theorem slope_zero : Tendsto s.slope atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds s.sublinear
    (Eventually.of_forall s.slope_nn) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have pos := grid_mono hn
  rw [grid_zero] at pos
  have h := s.concave.slope_anti_adjacent (mem_Ici.mpr (le_refl (0:ℝ))) (mem_Ici.mpr (grid_nn (n+1)))
    pos (grid_mono (Nat.lt_succ_self _))
  rw [show grid (n+1) - grid n = 2*π by rw [grid_step, add_sub_cancel_left], sub_zero] at h
  exact h

theorem shift_concave (n : ℕ) : ConcaveOn ℝ (Icc 0 (2*π)) (s.shift n) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb e
  have z := s.concave.2 (mem_Ici.mpr (add_nonneg (grid_nn n) hx.1))
    (mem_Ici.mpr (add_nonneg (grid_nn n) hy.1)) ha hb e
  simp only [shift, smul_eq_mul] at z ⊢
  rw [show grid n + (a*x + b*y) = a*(grid n+x) + b*(grid n+y) by
    linarith only [congrArg (· * grid n) e]]
  exact z

def sine (n : ℕ) := ∫ u in Ioc (s.length n) (s.length (n+1)), sin (ψ (s.σ*u))

theorem sine_test (n : ℕ) : s.sine n = Period.test (s.shift n) := by
  have inv (u : ℝ) (hu : u ∈ Ioc (s.shift n 0) (s.shift n (2*π)))
      (t : ℝ) (ht : t ∈ Icc 0 (2*π)) :
      ψ (s.σ*u) - grid n ≤ t ↔ u ≤ s.shift n t := by
    have mem : u ∈ Icc 0 (s.D (grid n + 2*π)) :=
      ⟨(s.base.trans (s.mono (add_nonneg (grid_nn n) le_rfl))).trans hu.1.le,hu.2⟩
    rw [sub_le_iff_le_add, add_comm t]
    exact s.sublevel _ (add_nonneg (grid_nn _) (by positivity)) u mem _
      (add_nonneg (grid_nn _) ht.1)
  have c : Continuous (s.shift n) := s.cont.comp (continuous_const.add continuous_id)
  have m : Monotone (s.shift n) := fun _ _ h => s.mono (add_le_add le_rfl h)
  have h := Period.slices (ψ := fun u => ψ (s.σ*u) - grid n) c m inv
  simp only [shift, add_zero, ← grid_step, show ∀ y, sin (y-grid n) = sin y from
    fun y => sin_sub_nat_mul_two_pi y n] at h
  exact h

theorem sine_nonneg (n : ℕ) : 0 ≤ s.sine n := by
  rw [s.sine_test]
  exact (Period.rigid (s.cont.comp (continuous_const.add continuous_id))
    (s.shift_concave n)).1

theorem linear {n : ℕ} (h : s.sine n = 0) (v : ℝ) (hv : v ∈ Icc 0 (2*π)) :
    s.D (grid n + v) = s.length n + v * s.slope n := by
  rw [s.sine_test] at h
  have c : Continuous (s.shift n) := s.cont.comp (continuous_const.add continuous_id)
  have d := s.shift_concave n
  have e := Period.straight d ((Period.rigid c d).2 h) v hv
  simpa only [shift, add_zero, ← grid_step, length, slope] using e

end Half

end Matheron.Contact.Jumps
