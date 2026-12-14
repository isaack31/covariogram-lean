import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace Matheron.Corner

variable {ι α : Type*} {π : ι → α} {a b : ι → ℝ}

/-- The two evaluations of a test. Indices with the same label can be
supported at either member of a single antipodal pair. -/
def transverse (π : ι → α) (a b : ι → ℝ) : Prop :=
  ∀ i j, π i ≠ π j → a i * b j + b i * a j = 0

private theorem nonzero_left (h : transverse π a b) (ha : ∃ k, a k ≠ 0)
    {x y : ι} (d : π x ≠ π y) (hx : a x ≠ 0 ∨ b x ≠ 0)
    (hy : a y ≠ 0 ∨ b y ≠ 0) : a x ≠ 0 := by
  intro ex
  have bx := hx.resolve_left (not_not.mpr ex)
  have kill : ∀ i j, π i ≠ π j → a i = 0 → b i ≠ 0 → a j = 0 := by
    intro i j ij e n
    have hij := h i j ij
    rw [e, zero_mul, zero_add] at hij
    exact (mul_eq_zero.mp hij).resolve_left n
  have ey := kill x y d ex bx
  obtain ⟨k, hk⟩ := ha
  apply hk
  by_cases e : π x = π k
  · exact kill y k (by rw [← e]; exact d.symm) ey (hy.resolve_left (not_not.mpr ey))
  · exact kill x k e ex bx

/-- Two active labels force opposite nonzero slopes and no other
active label. There is no assumption of a finite index set. -/
theorem two_classes (h : transverse π a b) (ha : ∃ k, a k ≠ 0) (hb : ∃ k, b k ≠ 0)
    {x y : ι} (d : π x ≠ π y) (hx : a x ≠ 0 ∨ b x ≠ 0)
    (hy : a y ≠ 0 ∨ b y ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧
      (∀ k, π k = π x → b k = c * a k) ∧
      (∀ k, π k = π y → b k = -c * a k) ∧
      (∀ k, π k ≠ π x → π k ≠ π y → a k = 0 ∧ b k = 0) := by
  have ax := nonzero_left h ha d hx hy
  have ay := nonzero_left h ha d.symm hy hx
  have rev : transverse π b a := fun i j ij => by
    rw [add_comm]
    exact h i j ij
  have bx := nonzero_left rev hb d hx.symm hy.symm
  let c := b x / a x
  have cn : c ≠ 0 := div_ne_zero bx ax
  have cx : b x = c * a x := (div_mul_cancel₀ _ ax).symm
  have second : ∀ k, π k ≠ π x → b k = -c * a k := by
    intro k e
    apply mul_left_cancel₀ ax
    have z := h x k e.symm
    rw [cx] at z
    linarith
  have first : ∀ k, π k ≠ π y → b k = c * a k := by
    intro k e
    apply mul_left_cancel₀ ay
    have z := h y k e.symm
    rw [second y d.symm] at z
    linarith
  refine ⟨c, cn, fun k e => first k (by rw [e]; exact d), fun k e => second k (by rw [e]; exact d.symm), ?_⟩
  intro k ex ey
  have z : c * a k = 0 := by linarith [first k ey, second k ex]
  exact ⟨(mul_eq_zero.mp z).resolve_left cn, (first k ey).trans z⟩

/-- A positive combination with zero atom cannot hide nonnegative
atoms of either summand. -/
theorem negative_line {u v c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 < c)
    (line : v = -c * u) : u = 0 ∧ v = 0 := by
  have h : u = 0 := by
    by_contra hn
    have := mul_pos hc (lt_of_le_of_ne hu (Ne.symm hn))
    linarith
  exact ⟨h, by rw [line, h, mul_zero]⟩

end Matheron.Corner
