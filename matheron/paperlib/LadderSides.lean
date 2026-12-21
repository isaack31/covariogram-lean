import TiltedJumps

/-! A side of the sublevel interval sampled at successive levels.
The grid spacing is arbitrary. A flat last part causes no extra atom. -/
open Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact.Jumps

structure Side where
  σ : ℝ
  sign : |σ| = 1
  x : ℕ → ℝ
  r : ℕ → ℝ
  θ : ℕ → ℝ
  base : x 0 = 0
  start : r 0 = 0
  levels : StrictMono r
  mono : Antitone θ
  nonneg : ∀ n, 0 ≤ θ n
  zero : Tendsto θ atTop (𝓝 0)
  step : ∀ n, x (n+1) = x n + (r (n+1) - r n) * θ n

namespace Side
variable (s : Side)

def drop (n : ℕ) := s.θ n - s.θ (n+1)
def signed (n : ℕ) := s.σ * s.θ n
def loc (n : ℕ) := s.σ * s.x (n+1)
def tilt (d : ℝ) (n : ℕ) := s.θ n / (1 - d * s.signed n)

theorem drop_nonneg (n : ℕ) : 0 ≤ s.drop n :=
  sub_nonneg.mpr (s.mono (Nat.le_succ n))

theorem total : HasSum s.drop (s.θ 0) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg s.drop_nonneg _).mpr
  simp only [drop, Finset.sum_range_sub']
  simpa using s.zero.const_sub (s.θ 0)

theorem bound (n : ℕ) : |s.signed n| ≤ s.θ 0 := by
  rw [signed, abs_mul, s.sign, one_mul, abs_of_nonneg (s.nonneg n)]
  exact s.mono (Nat.zero_le n)

theorem atom (h : 0 < s.θ 0) : ∃ n, 0 < s.drop n ∧ s.loc n ≠ 0 := by
  have inc : Monotone s.x := monotone_nat_of_le_succ fun n => by
    rw [s.step]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr
      (s.levels (Nat.lt_succ_self n)).le) (s.nonneg n))
  have p : 0 < s.x 1 := by
    rw [show (1:ℕ) = 0+1 from rfl, s.step, s.base, zero_add]
    exact mul_pos (sub_pos.mpr (s.levels (Nat.lt_succ_self _))) h
  have first : s.σ ≠ 0 := abs_pos.mp (by rw [s.sign]; norm_num)
  by_contra! no
  have all (n : ℕ) : s.drop n = 0 := (s.drop_nonneg n).eq_or_lt.elim Eq.symm fun hn =>
    False.elim ((mul_ne_zero first (p.trans_le (inc (Nat.succ_pos n))).ne') (no n hn))
  have e := s.total.tsum_eq
  simp only [all, tsum_zero] at e
  exact h.ne e

theorem tilt_zero (d : ℝ) : Tendsto (s.tilt d) atTop (𝓝 0) := by
  have hz : Tendsto s.signed atTop (𝓝 0) := by simpa using! s.zero.const_mul s.σ
  simpa using! s.zero.div ((hz.const_mul d).const_sub 1) (by simp)

theorem tilt_drop {d : ℝ} (hd : |d| * s.θ 0 ≤ 1 / 2) (n : ℕ) :
    s.tilt d n - s.tilt d (n+1) =
      s.drop n / denom (s.signed n) (s.signed (n+1)) d := by
  have p (i : ℕ) : 0 < 1 - d * s.signed i := by
    have e : |d * s.signed i| ≤ 1/2 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (s.bound _) (abs_nonneg _)).trans hd
    linarith [(abs_le.mp e).2]
  unfold tilt drop denom
  have e := p n
  have f := p (n+1)
  field_simp
  unfold signed
  ring

end Side

structure Ladder where
  l : Side
  r : Side
  live : 0 < l.θ 0 ∨ 0 < r.θ 0

namespace Ladder
variable (P : Ladder)

def drops : Drops (ℕ ⊕ ℕ) :=
  have D₁ : P.l.θ 0 ≤ 1 + P.l.θ 0 + P.r.θ 0 := by linarith [P.r.nonneg 0]
  have D₂ : P.r.θ 0 ≤ 1 + P.l.θ 0 + P.r.θ 0 := by linarith [P.l.nonneg 0]
  { u := Sum.elim P.l.loc P.r.loc
    μ := Sum.elim P.l.drop P.r.drop
    p := Sum.elim P.l.signed P.r.signed
    q := Sum.elim (fun n => P.l.signed (n+1)) (fun n => P.r.signed (n+1))
    D := 1 + P.l.θ 0 + P.r.θ 0
    pos := by linarith [P.l.nonneg 0, P.r.nonneg 0]
    left := fun i => Sum.rec (fun n => (P.l.bound n).trans D₁)
      (fun n => (P.r.bound n).trans D₂) i
    right := fun i => Sum.rec (fun n => (P.l.bound (n+1)).trans D₁)
      (fun n => (P.r.bound (n+1)).trans D₂) i
    mass := Summable.sum _ P.l.total.summable P.r.total.summable
    nonneg := fun i => Sum.rec P.l.drop_nonneg P.r.drop_nonneg i
    atom := by
      rcases P.live with hl | hr
      · obtain ⟨i,h⟩ := P.l.atom hl
        exact ⟨.inl i,h⟩
      · obtain ⟨i,h⟩ := P.r.atom hr
        exact ⟨.inr i,h⟩ }

def level : ℕ ⊕ ℕ → ℝ := Sum.elim (fun n => P.l.r (n+1)) (fun n => P.r.r (n+1))

end Ladder

end Matheron.Contact.Jumps
