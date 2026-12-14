import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-! The vertical Laplace series is multiplied by t², so each coefficient is
homogeneous of its own index. Only finite Cauchy products are used here. -/

open Finset
noncomputable section
namespace Matheron.Moments

abbrev Seq := ℕ → ℂ
abbrev Kernel := ℕ → ℕ → ℂ

def mix (k : Kernel) (u v : Seq) (n : ℕ) : ℂ :=
  ∑ p ∈ antidiagonal n, k p.1 p.2 * u p.1 * v p.2

def conv (u v : Seq) (n : ℕ) : ℂ :=
  ∑ p ∈ antidiagonal n, u p.1 * v p.2

def Starts (u : Seq) (i : ℕ) := ∀ n < i, u n = 0

def deg (i : ℕ) := i + i % 2

def EvenKernel (k : Kernel) :=
  k 0 0 = 0 ∧ ∀ p q, (p+q)%2 = 1 → k p q = 0

variable {k : Kernel} {u v : Seq} {i j : ℕ}

private theorem lower (f : ℕ × ℕ → ℂ) (z : ∀ a b, a < i ∨ b < j → f (a,b) = 0)
    {n : ℕ} (h : n ≤ i+j) :
    ∑ p ∈ antidiagonal n, f p = if n = i+j then f (i,j) else 0 := by
  split
  · next e =>
      subst n
      refine sum_eq_single_of_mem (i,j) (mem_antidiagonal.mpr rfl) ?_
      rintro ⟨a,b⟩ hab ne
      have hh : a+b = i+j := mem_antidiagonal.mp hab
      apply z
      simp only [ne_eq, Prod.mk.injEq] at ne
      omega
  · next e =>
      apply sum_eq_zero
      rintro ⟨a,b⟩ hab
      have hh : a+b = n := mem_antidiagonal.mp hab
      exact z a b (by omega)

theorem conv_low (x : Starts u i) (y : Starts v j) {n : ℕ} (h : n ≤ i+j) :
    conv u v n = if n = i+j then u i * v j else 0 := by
  apply lower _ _ h
  rintro a b (l|l)
  · exact mul_eq_zero_of_left (x a l) _
  · exact mul_eq_zero_of_right _ (y b l)

theorem mix_low (x : Starts u i) (y : Starts v j) {n : ℕ} (h : n ≤ i+j) :
    mix k u v n = if n = i+j then k i j * u i * v j else 0 := by
  apply lower _ _ h
  rintro a b (l|l)
  · simp [x a l]
  · simp [y b l]

theorem mix_start (e : EvenKernel k) (x : Starts u i) (y : Starts v j) :
    Starts (mix k u v) (deg (i+j)) := by
  intro n hn
  unfold deg at hn
  rw [mix_low x y (by omega)]
  split
  · rw [e.2 i j (by omega),zero_mul,zero_mul]
  · rfl

theorem mix_two (e : EvenKernel k) (x : u 0 = 1) (y : v 0 = 1) :
    Starts (mix k u v) 2 ∧
    mix k u v 2 = k 2 0 * u 2 + k 1 1 * u 1 * v 1 + k 0 2 * v 2 := by
  have h : k 1 0 = 0 := e.2 1 0 rfl
  have g : k 0 1 = 0 := e.2 0 1 rfl
  constructor
  · intro n hn
    rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl <;>
      simp [mix, Nat.sum_antidiagonal_succ, e.1,h,g]
  · simp [mix, Nat.sum_antidiagonal_succ,x,y]
    ring

private theorem top (f : ℕ × ℕ → ℂ) (z : ∀ a b, a < i → f (a,b) = 0) :
    ∑ p ∈ antidiagonal (deg i), f p =
      f (deg i,0) + (if i%2 = 1 then f (i,1) else 0) := by
  have m : (deg i,0) ∈ antidiagonal (deg i) := mem_antidiagonal.mpr rfl
  rw [← add_sum_erase _ _ m]
  congr 1
  split
  · next hi =>
      refine sum_eq_single_of_mem (i,1)
        (mem_erase.mpr ⟨by simp,mem_antidiagonal.mpr (by simp [deg,hi])⟩) ?_
      rintro ⟨a,b⟩ hab ne
      obtain ⟨hn,hm⟩ := mem_erase.mp hab
      have he : a+b = deg i := mem_antidiagonal.mp hm
      simp only [ne_eq, Prod.mk.injEq, deg] at ne hn he
      exact z a b (by omega)
  · next hi =>
      apply sum_eq_zero
      rintro ⟨a,b⟩ hab
      obtain ⟨hn,hm⟩ := mem_erase.mp hab
      have he : a+b = deg i := mem_antidiagonal.mp hm
      simp only [ne_eq, Prod.mk.injEq, deg] at hn he
      exact z a b (by omega)

theorem mix_left (e : EvenKernel k) (x : Starts u i) (y : v 0 = 1) :
    mix k u v (deg i) = k (deg i) 0 * u (deg i) + k i 1 * u i * v 1 := by
  unfold mix
  rw [top _ (fun a b l => by simp [x a l])]
  split
  · simp [y]
  · next h => simp [y, e.2 i 1 (by omega)]

theorem mix_right (e : EvenKernel k) (x : u 0 = 1) (y : Starts v j) :
    mix k u v (deg j) = k 0 (deg j) * v (deg j) + k 1 j * v j * u 1 := by
  have g : EvenKernel (fun a b => k b a) :=
    ⟨e.1,fun a b h => e.2 b a (by omega)⟩
  rw [← mix_left g y x]
  unfold mix
  exact sum_bij' (fun p _ => p.swap) (fun p _ => p.swap)
    (fun p h => mem_antidiagonal.mpr ((add_comm _ _).trans (mem_antidiagonal.mp h)))
    (fun p h => mem_antidiagonal.mpr ((add_comm _ _).trans (mem_antidiagonal.mp h)))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => mul_right_comm _ _ _)

/-- The diagonal of the difference of the two products, before normalization. -/
def Balance (k : Kernel) (u v u' v' : Seq) : Prop :=
  conv (mix k u v) (mix k u' v') = conv (mix k u' v) (mix k u v')

private theorem cross {u' v' : Seq} (h : Balance k u v u' v') (n : ℕ) :
    conv (mix k (u-u') v) (mix k u (v-v')) n =
    conv (mix k u v) (mix k (u-u') (v-v')) n := by
  have l (a b c : Seq) (m : ℕ) : mix k (a-b) c m = mix k a c m - mix k b c m := by
    simp [mix, mul_sub, sub_mul, sum_sub_distrib]
  have r (a b c : Seq) (m : ℕ) : mix k a (b-c) m = mix k a b m - mix k a c m := by
    simp [mix, mul_sub, sum_sub_distrib]
  have swap : conv (mix k u' v) (mix k u v) n = conv (mix k u v) (mix k u' v) n := by
    unfold conv
    rw [← Nat.sum_antidiagonal_swap (f := fun p => mix k u' v p.1 * mix k u v p.2)]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have hn := congrFun h n
  unfold conv at hn swap ⊢
  simp only [l,r,sub_mul,mul_sub,sum_sub_distrib]
  linear_combination -swap - hn

/-- At the first possibly nonzero degree only one entry per edge and one
interior entry can contribute. No sign hypothesis on that entry is used. -/
theorem leading {u' v' : Seq} (h : Balance k u v u' v') (e : EvenKernel k)
    (x : u 0 = 1) (y : v 0 = 1) (a : Starts (u-u') i) (b : Starts (v-v') j) :
    (k (deg i) 0 * (u-u') (deg i) + k i 1 * (u-u') i * v 1) *
      (k 0 (deg j) * (v-v') (deg j) + k 1 j * (v-v') j * u 1) =
    (k 2 0 * u 2 + k 1 1 * u 1 * v 1 + k 0 2 * v 2) *
      ((if deg i+deg j = 2+(i+j) then k i j else 0) * (u-u') i * (v-v') j) := by
  have n : deg i + deg j ≤ 2 + (i+j) := by unfold deg; omega
  have sx : Starts (mix k (u-u') v) (deg i) := mix_start e a (j := 0) (by intro m hm;omega)
  have sy : Starts (mix k u (v-v')) (deg j) := by
    simpa using mix_start e (u := u) (i := 0) (by intro m hm;omega) b
  have both : Starts (mix k (u-u') (v-v')) (i+j) := by
    intro m hm
    rw [mix_low a b (le_of_lt hm), ite_eq_right (ne_of_lt hm)]
  obtain ⟨t,z⟩ := mix_two e x y
  have c := cross h (deg i + deg j)
  rw [conv_low sx sy le_rfl, ite_eq_left rfl, mix_left e a y, mix_right e x b,
      conv_low t both n, z, mix_low a b le_rfl, ite_eq_left rfl] at c
  split_ifs at c ⊢ <;> simpa using c

end Matheron.Moments
