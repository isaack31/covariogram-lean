import MomentEdges
import MomentTest

open Set MeasureTheory Matheron.Moments
open scoped Pointwise
noncomputable section
namespace Matheron.Fibre.Modes.Lift

variable {n : ℕ} {C D : Set Base}

private theorem coefficients (c : Shape C) (d : Shape D) (n : ℕ) :
    ∃ k : ℕ → ℕ → ℝ, (∀ r s : ℝ, 0 ≤ r → 0 ≤ s →
      realMoment n (r • C + s • D) = eval k (n+2) r s) ∧
      (Odd n → ∀ i j, k i j = 0) := by
  by_cases h : Odd n
  · exact ⟨fun _ _ => 0,fun r s _ _ => by simp [odd_zero c d h,eval],fun _ _ _ => rfl⟩
  obtain ⟨k,e⟩ := polynomial c d n
  exact ⟨k,e,fun l => (h l).elim⟩

private theorem swap {k : ℕ → ℕ → ℝ} (n : ℕ) (r s : ℝ) :
    eval k n s r = eval (fun i j => k j i) n r s := by
  unfold eval
  rw [← Finset.Nat.sum_antidiagonal_swap (f := fun p => k p.1 p.2 * s^p.1 * r^p.2)]
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

def Formula (C D : Set Base) (k : Kernel) :=
  ∀ n : ℕ, ∀ r s : ℝ, 0 ≤ r → 0 ≤ s →
    (∫ w in r • C + s • D, heightPower n w) =
    Moments.mix k (fun i => (r:ℂ)^i) (fun j => (s:ℂ)^j) (n+2)

theorem kernel (c : Shape C) (d : Shape D) : ∃ k, Edges k ∧ Formula C D k := by
  choose a law parity using coefficients c d
  let k : Kernel := fun i j =>
    if i+j < 2 then 0 else (a (i+j-2) i j : ℂ) / ((i+j-2).factorial : ℂ)
  have read (i j n : ℕ) (u : i+j = n+2) :
      k i j = (a n i j : ℂ) / (n.factorial : ℂ) := by
    simp [k,u]
  have nz (i j n : ℕ) (u : i+j = n+2) (p : 0 < a n i j) : k i j ≠ 0 := by
    rw [read i j n u]
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr p.ne') (by exact_mod_cast n.factorial_ne_zero)
  refine ⟨k,⟨⟨rfl,?_⟩,?_⟩,?_⟩
  · intro i j e
    unfold k
    split
    · rfl
    · have h : Odd (i+j-2) := Nat.odd_iff.mpr (by omega)
      rw [parity _ h,Complex.ofReal_zero,zero_div]
  · intro N hp he
    let n := N - 2
    have eq : N = n+2 := by unfold n;omega
    have ev : Even n := Nat.even_iff.mpr (by omega)
    have x := first_edge c d ev (law n)
    have y := first_edge d c ev (k := fun i j => a n j i) (fun r s hr hs => by
      rw [add_comm,law n s r hs hr,swap])
    rw [eq]
    exact ⟨nz _ _ n (by omega) y.1,nz _ _ n (by omega) x.1,
      nz _ _ n (by omega) y.2,nz _ _ n (by omega) x.2⟩
  · intro n r s hr hs
    have j (w : Base) : heightPower n w = ((height w ^ n : ℝ) : ℂ) / (n.factorial : ℂ) := by
      simp [heightPower,height]
    simp_rw [j]
    rw [integral_div,integral_complex_ofReal,show (∫ w in r • C + s • D, height w ^ n) =
      realMoment n (r • C + s • D) from rfl,law n r s hr hs,eval,Complex.ofReal_sum,
      Finset.sum_div,Moments.mix]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [read _ _ n (Finset.mem_antidiagonal.mp hp)]
    push_cast
    ring

end Matheron.Fibre.Modes.Lift
