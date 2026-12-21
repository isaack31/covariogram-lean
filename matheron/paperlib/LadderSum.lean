import LadderSides

/-! Summation by parts on the original level grid. No inverse of the
tilted phase and no rearrangement of a conditionally convergent
oscillatory integral are needed. -/
open Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact.Jumps

private theorem telescope (p : ℕ → ℝ) (z : ℕ → ℂ) (h : z 0 = 0) (N : ℕ) :
    (∑ n ∈ Finset.range N, (p n : ℂ) * (z (n+1) - z n)) =
      (∑ n ∈ Finset.range N, Complex.ofReal (p n - p (n+1)) * z (n+1)) + p N * z N := by
  induction N with
  | zero => simp [h]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Complex.ofReal_sub]
    ring

namespace Side
variable (s : Side)

def z (b d : ℝ) (n : ℕ) := kernel (b * (d * (s.σ * s.x n) - s.r n))

def bands (b d : ℝ) (N : ℕ) :=
  ∑ n ∈ Finset.range N, (s.tilt d n : ℂ) * (s.z b d (n+1) - s.z b d n)

def jump (b d : ℝ) (n : ℕ) : ℂ :=
  Complex.ofReal (s.drop n / denom (s.signed n) (s.signed (n+1)) d) * s.z b d (n+1)

theorem summable_jump (b : ℝ) {d : ℝ} (hd : |d| * s.θ 0 ≤ 1 / 2) :
    Summable (s.jump b d) := by
  apply Summable.of_norm_bounded ((s.total.summable.mul_left 4).mul_right 2)
  intro n
  have bnd := (denom_bounds (s.bound n) (s.bound (n+1)) hd).1
  have pos : 0 < denom (s.signed n) (s.signed (n+1)) d := by linarith
  rw [jump, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (s.drop_nonneg _) pos.le)]
  refine mul_le_mul ((div_le_iff₀ pos).mpr ?_) (norm_kernel _) (norm_nonneg _)
    (mul_nonneg (by norm_num) (s.drop_nonneg n))
  linarith only [mul_le_mul_of_nonneg_left bnd (s.drop_nonneg n)]

theorem limit_bands (b : ℝ) {d : ℝ} (hd : |d| * s.θ 0 ≤ 1 / 2) :
    Tendsto (s.bands b d) atTop (𝓝 (∑' i, s.jump b d i)) := by
  have z0 : s.z b d 0 = 0 := by simp [z, s.base, s.start]
  have tail : Tendsto (fun n => (s.tilt d n : ℂ) * s.z b d n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (show Tendsto (fun n => |s.tilt d n| * 2) atTop (𝓝 0) by
        simpa using (s.tilt_zero d).abs.mul_const 2)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_kernel _) (abs_nonneg _)
  have lim := ((s.summable_jump b hd).hasSum.tendsto_sum_nat).add tail
  rw [add_zero] at lim
  refine lim.congr' (Eventually.of_forall fun N => ?_)
  rw [bands, telescope _ _ z0]
  simp only [s.tilt_drop hd, jump]

end Side

namespace Ladder
variable (P : Ladder)

def partialWave (b d : ℝ) (n : ℕ) := ‖P.l.bands b d n + P.r.bands b d n‖

def raw (b d : ℝ) (i : ℕ ⊕ ℕ) : ℂ :=
  (P.drops.weight d i : ℂ) * kernel (b * (d * P.drops.u i - P.level i))

theorem small_sides {d : ℝ} (hd : |d| * P.drops.D ≤ 1/2) :
    |d| * P.l.θ 0 ≤ 1/2 ∧ |d| * P.r.θ 0 ≤ 1/2 := by
  change |d| * (1 + P.l.θ 0 + P.r.θ 0) ≤ 1/2 at hd
  constructor <;> apply le_trans _ hd <;>
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _) <;>
    linarith [P.l.nonneg 0, P.r.nonneg 0]

theorem limit_raw (b : ℝ) {d : ℝ} (hd : |d| * P.drops.D ≤ 1/2) :
    Summable (P.raw b d) ∧ Tendsto (P.partialWave b d) atTop (𝓝 ‖∑' i, P.raw b d i‖) := by
  obtain ⟨hl,hr⟩ := P.small_sides hd
  have h : HasSum (P.raw b d) ((∑' i, P.l.jump b d i) + ∑' i, P.r.jump b d i) :=
    HasSum.sum (P.l.summable_jump b hl).hasSum (P.r.summable_jump b hr).hasSum
  rw [h.tsum_eq]
  exact ⟨h.summable, ((P.l.limit_bands b hl).add (P.r.limit_bands b hr)).norm⟩

end Ladder

end Matheron.Contact.Jumps
