import JumpSeries

/-! Exact Möbius tilt of the signed left and right slopes. Both
denominators are separated from zero on a common interval. -/
open Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact.Jumps

variable {ι : Type*}

def denom (p q d : ℝ) : ℝ := (1 - d*p) * (1 - d*q)

theorem denom_bounds {p q D d : ℝ} (hp : |p| ≤ D) (hq : |q| ≤ D)
    (hd : |d| * D ≤ 1/2) :
    1/4 ≤ denom p q d ∧ |denom p q d - 1| ≤ 3 * (|d| * D) := by
  have aux (x : ℝ) (hx : |x| ≤ D) : |d*x| ≤ |d| * D := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have f := aux p hp
  have g := aux q hq
  have l := (abs_le.mp (f.trans hd)).2
  have u := (abs_le.mp (g.trans hd)).2
  constructor
  · unfold denom
    nlinarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u)]
  · rw [show denom p q d - 1 = -(d*p) * (1 - d*q) - d*q by unfold denom; ring]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_neg]
    have b : |1-d*q| ≤ 2 := (abs_sub _ _).trans (by rw [abs_one]; linarith)
    exact (add_le_add (mul_le_mul f b (abs_nonneg _) ((abs_nonneg _).trans f)) g).trans
      (by linarith)

/-- A drop records its position, base mass, and the two signed slopes.
Zero masses may be retained when enumerating the levels. -/
structure Drops (ι : Type*) where
  u : ι → ℝ
  μ : ι → ℝ
  p : ι → ℝ
  q : ι → ℝ
  D : ℝ
  pos : 0 < D
  left : ∀ i, |p i| ≤ D
  right : ∀ i, |q i| ≤ D
  mass : Summable μ
  nonneg : ∀ i, 0 ≤ μ i
  atom : ∃ i, 0 < μ i ∧ u i ≠ 0

namespace Drops
variable (s : Drops ι) {a d : ℝ}

def weight (d : ℝ) (i : ι) : ℝ := s.μ i / denom (s.p i) (s.q i) d

theorem control (hd : |d| * s.D ≤ 1 / 2) (i : ι) :
    0 ≤ s.weight d i ∧ s.weight d i ≤ 4 * s.μ i := by
  have b := (denom_bounds (s.left i) (s.right i) hd).1
  have p : 0 < denom (s.p i) (s.q i) d := by linarith
  refine ⟨div_nonneg (s.nonneg _) p.le, (div_le_iff₀ p).mpr ?_⟩
  linarith only [mul_le_mul_of_nonneg_left b (s.nonneg i)]

theorem drift (ha : 0 < a) (hlt : a < 1) (hd : |d| * s.D ≤ 1 / 2) (i : ι) :
    |s.weight d i - s.weight (a*d) i| ≤ 24 * s.D * |d| * s.weight (a*d) i := by
  have small : |a*d| * s.D ≤ |d| * s.D := by
    rw [abs_mul, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) hlt.le) s.pos.le
  let A := denom (s.p i) (s.q i) d
  let B := denom (s.p i) (s.q i) (a*d)
  obtain ⟨hA,bA⟩ := denom_bounds (s.left i) (s.right i) hd
  have bB := (denom_bounds (s.left i) (s.right i) (small.trans hd)).2
  have p : 0 < A := lt_of_lt_of_le (by norm_num) hA
  have gap : |B-A| ≤ 6 * (|d| * s.D) := by
    rw [show B-A = (B-1)-(A-1) by ring]
    apply (abs_sub _ _).trans
    unfold A B
    linarith
  have ratio : |(B-A)/A| ≤ 24 * s.D * |d| := by
    rw [abs_div, abs_of_pos p, div_le_iff₀ p]
    have h : 1/4 ≤ A := hA
    linarith only [gap, mul_le_mul_of_nonneg_left h (mul_nonneg (abs_nonneg d) s.pos.le)]
  have e : s.weight d i - s.weight (a*d) i = (B-A)/A * s.weight (a*d) i := by
    change s.μ i/A - s.μ i/B = (B-A)/A * (s.μ i/B)
    have pb : 0 < B := lt_of_lt_of_le (by norm_num)
      (denom_bounds (s.left i) (s.right i) (small.trans hd)).1
    field_simp
  have nonneg := (s.control (small.trans hd) i).1
  rw [e, abs_mul, abs_of_nonneg nonneg]
  exact mul_le_mul_of_nonneg_right ratio nonneg

def orbit (ha : 0 < a) (hlt : a < 1) (h : d ≠ 0) (hd : |d| * s.D ≤ 1 / 2) :
    Orbit ι a :=
  have small (n : ℕ) : |a^n*d| * s.D ≤ 1/2 := by
    rw [abs_mul, abs_of_pos (pow_pos ha n)]
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _)
      (pow_le_one₀ ha.le hlt.le)) s.pos.le).trans hd
  have z : Tendsto (fun n : ℕ => a^n*d) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le hlt).mul_const d
  { x := fun n => a^n*d
    u := s.u
    μ := s.μ
    w := fun n => s.weight (a^n*d)
    M := 24 * s.D
    pos := ha
    small := hlt
    ne := fun n => mul_ne_zero (pow_ne_zero _ ha.ne') h
    step := fun n => by rw [pow_succ', mul_assoc]
    zero := z
    mass := s.mass
    nonneg := s.nonneg
    atom := s.atom
    weight := fun n i => (s.control (small n) i).1
    bound := fun n i => (s.control (small n) i).2
    limit := fun i => by
      have c : ContinuousAt (fun x => s.weight x i) 0 := by
        unfold weight denom
        fun_prop (disch := norm_num)
      simpa [Function.comp_def, weight, denom] using c.tendsto.comp z
    slope := mul_nonneg (by norm_num) s.pos.le
    drift := fun n i => by
      rw [pow_succ', mul_assoc a]
      exact s.drift ha hlt (small n) i }

end Drops

end Matheron.Contact.Jumps
