import LadderSum

/-! A zero forces phase alignment precisely where slope mass is present.
The two scales need not be commensurable a priori. -/
open Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact.Jumps

namespace Ladder
variable (P : Ladder) {b : ℝ}

@[simp] theorem weight_zero (i : ℕ ⊕ ℕ) :
    P.drops.weight 0 i = P.drops.μ i := by simp [Drops.weight, denom]

theorem alignment (h : Tendsto (P.partialWave b 0) atTop (𝓝 0)) (i : ℕ ⊕ ℕ)
    (hi : 0 < P.drops.μ i) : Complex.exp (↑(b * -P.level i) * Complex.I) = 1 := by
  obtain ⟨s,e⟩ := P.limit_raw b (d := 0) (by norm_num)
  have z : ∑' i, P.raw b 0 i = 0 := norm_eq_zero.mp (tendsto_nhds_unique e h)
  have r := Complex.hasSum_re s.hasSum
  rw [z, Complex.zero_re] at r
  have n (j : ℕ ⊕ ℕ) : 0 ≤ (P.raw b 0 j).re := by
    simp only [raw, weight_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact mul_nonneg (P.drops.nonneg _) (re_kernel_nonneg _)
  have zero : (P.raw b 0 i).re = 0 := by
    refine le_antisymm ?_ (n i)
    simpa using (r.summable.sum_le_tsum {i} (fun j _ => n j)).trans r.tsum_eq.le
  simp only [raw, weight_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, zero_sub] at zero
  have E := (mul_eq_zero.mp zero).resolve_left hi.ne'
  have K : kernel (b * -P.level i) = 0 := by
    apply norm_eq_zero.mp
    nlinarith [norm_kernel_sq (b * -P.level i)]
  exact (sub_eq_zero.mp K).symm

theorem limit_aligned (h : Tendsto (P.partialWave b 0) atTop (𝓝 0)) {d : ℝ}
    (hd : |d| * P.drops.D ≤ 1 / 2) :
    Tendsto (P.partialWave b d) atTop (𝓝 ‖wave (P.drops.weight d) P.drops.u (b*d)‖) := by
  have e : (∑' i, P.raw b d i) = wave (P.drops.weight d) P.drops.u (b*d) := by
    refine tsum_congr fun i => ?_
    rcases (P.drops.nonneg i).eq_or_lt with hz | hi
    · simp [raw, Drops.weight, ← hz]
    rw [raw, show b * (d * P.drops.u i - P.level i) =
      b*d*P.drops.u i + b * -P.level i by ring]
    simp only [kernel, Complex.ofReal_add, add_mul, Complex.exp_add, P.alignment h i hi, mul_one]
  rw [← e]
  exact (P.limit_raw b hd).2

end Ladder

end Matheron.Contact.Jumps
