import AffineBand
import LadderAlignment

/-! Recover the jump series from ordinary integrals on each truncated
half-line. Only the sum of the two complex integrals is put in modulus. -/
open Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact.Jumps

open MeasureTheory Set

namespace Side
variable (s : Side) {ψ : ℝ → ℝ} {d : ℝ}

def AffineLevels (ψ : ℝ → ℝ) : Prop :=
  ∀ n, 0 < s.θ n → ∀ v ∈ Icc 0 (s.r (n+1) - s.r n),
    ψ (s.σ * (s.x n + v * s.θ n)) = s.r n + v

def integrand (ψ : ℝ → ℝ) (b d u : ℝ) : ℂ :=
  (b * Complex.I) * phase (b * Complex.I) (d * s.σ) u (ψ (s.σ * u))

def cut (ψ : ℝ → ℝ) (b d : ℝ) (N : ℕ) :=
  ∫ u in (0:ℝ)..s.x N, s.integrand ψ b d u

theorem cut_eq (hψ : s.AffineLevels ψ) (b : ℝ) (hd : |d| * s.θ 0 ≤ 1 / 2) (N : ℕ) :
    s.cut ψ b d N = s.bands b d N := by
  have p (n : ℕ) : 1 - d * s.σ * s.θ n ≠ 0 := by
    have e : |d * s.σ * s.θ n| ≤ 1/2 := by
      rw [mul_assoc, abs_mul]
      exact (mul_le_mul_of_nonneg_left (s.bound _) (abs_nonneg _)).trans hd
    linarith [(abs_le.mp e).2]
  have F (n : ℕ) := affine_band (b * Complex.I) (ψ := fun u => ψ (s.σ * u))
    (sub_nonneg.mpr (s.levels (Nat.lt_succ_self n)).le)
    (s.nonneg n) (s.step n) (p n) (hψ n)
  have e (n : ℕ) : phase (b * Complex.I) (d*s.σ) (s.x n) (s.r n) = 1 - s.z b d n := by
    rw [z, kernel, sub_sub_cancel, phase, mul_assoc d]
    congr 1
    push_cast
    ring
  have int (n : ℕ) : IntervalIntegrable (s.integrand ψ b d) volume (s.x n) (s.x (n+1)) :=
    (F n).1
  have sum := intervalIntegral.sum_integral_adjacent_intervals (n := N) (fun n _ => int n)
  rw [s.base] at sum
  rw [cut, ← sum, bands]
  refine Finset.sum_congr rfl fun n _ => ?_
  refine (F n).2.trans ?_
  rw [show s.r n + (s.r (n+1)-s.r n) = s.r (n+1) by ring, e, e, tilt, signed, mul_assoc d s.σ]
  ring

end Side

namespace Ladder
variable (P : Ladder) {ψ : ℝ → ℝ} {b t : ℝ}

/-- The two half-intervals may have different lengths and grids. -/
def truncation (ψ : ℝ → ℝ) (b d : ℝ) (n : ℕ) :=
  ‖P.l.cut ψ b d n + P.r.cut ψ b d n‖

def Represents (ψ : ℝ → ℝ) (A : ℝ → ℂ) (b t : ℝ) : Prop :=
  ∀ᶠ d in 𝓝 (0:ℝ), Tendsto (P.truncation ψ b d) atTop (𝓝 ‖A (t+d)‖)

theorem jump_formula {H : ℝ → ℂ} (hl : P.l.AffineLevels ψ) (hr : P.r.AffineLevels ψ)
    (rep : P.Represents ψ H b t) (hz : H t = 0) :
    ∀ᶠ d in 𝓝 (0:ℝ), ‖H (t+d)‖ = ‖wave (P.drops.weight d) P.drops.u (b*d)‖ := by
  have eq {d : ℝ} (hd : |d| * P.drops.D ≤ 1/2) :
      P.truncation ψ b d = P.partialWave b d := by
    obtain ⟨hl',hr'⟩ := P.small_sides hd
    funext n
    rw [truncation, partialWave, P.l.cut_eq hl b hl', P.r.cut_eq hr b hr']
  have zero : Tendsto (P.partialWave b 0) atTop (𝓝 0) := by
    rw [← eq (by norm_num)]
    simpa [hz] using rep.self_of_nhds
  have near : ∀ᶠ d in 𝓝 (0:ℝ), |d| * P.drops.D < 1 / 2 :=
    (continuous_abs.continuousAt.mul_const _).eventually
      (gt_mem_nhds (by norm_num : |(0 : ℝ)| * P.drops.D < 1/2))
  filter_upwards [near, rep] with d hd h
  rw [eq hd.le] at h
  exact tendsto_nhds_unique h (P.limit_aligned zero hd.le)

end Ladder

end Matheron.Contact.Jumps
