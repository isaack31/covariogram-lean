import AngularGeometry

/-! A group of long cells has a last time. The mass levels are imposed
by inequalities on the logarithm, so equality at the lower end is allowed. -/
open MeasureTheory Set Metric
open scoped ENNReal
namespace Matheron.Contact

theorem long_last {S : Set ℕ} {d : ℕ → ℕ} (ne : S.Nonempty)
    (scale : ∀ i ∈ S, 1 ≤ d i ∧ 30*d i ≤ i)
    (apart : ∀ i ∈ S, ∀ j ∈ S, i < j →
      Real.exp (-(i:ℝ) + d i - 1/2) ≤ 2 * Real.exp (-(j:ℝ) + 2*d j)) :
    ∃ k ∈ S, ∀ i ∈ S, i ≤ k ∧ k ≤ i + 3*d k ∧ 9*k ≤ 10*i := by
  have span (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) (lt : i < j) :
      j ≤ i + 3*d j := by
    have two : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have e := (apart i hi j hj lt).trans
      (mul_le_mul_of_nonneg_right two (Real.exp_pos _).le)
    rw [← Real.exp_add,Real.exp_le_exp] at e
    have a : (1:ℝ) ≤ d i := by exact_mod_cast (scale i hi).1
    have b : (1:ℝ) ≤ d j := by exact_mod_cast (scale j hj).1
    exact_mod_cast (show (j:ℝ) ≤ i + 3*(d j:ℝ) by linarith only [e,a,b])
  have bd : BddAbove S := by
    obtain ⟨i,hi⟩ := ne
    refine ⟨2*i,fun j hj => ?_⟩
    by_cases lt : i < j
    · have hspan := span i hi j hj lt
      have hscale := (scale j hj).2
      omega
    · omega
  have hk := Nat.sSup_mem ne bd
  refine ⟨sSup S,hk,fun i hi => ?_⟩
  have le := le_csSup bd hi
  have sc := (scale _ hk).2
  rcases le.eq_or_lt with h|h
  · omega
  · have := span i hi _ hk h
    omega

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] (μ : Measure X)

def AtLevel (x : X) (n d j : ℕ) : Prop :=
  LongCell μ x n d ∧ (j:ℝ) ≤ -Real.log (outerMass μ x n d) ∧
    -Real.log (outerMass μ x n d) < (j:ℝ) + 1

variable [IsFiniteMeasure μ]

theorem long_separation {x : X} {n m d e j : ℕ} (hd : 4 ≤ d)
    (first : AtLevel μ x n d j) (last : AtLevel μ x m e j)
    (small : μ.real (ball x (Real.exp (-(n:ℝ) + d - 1/2))) ≤ Real.exp (-(d:ℝ))) :
    Real.exp (-(n:ℝ) + d - 1/2) ≤ 2 * Real.exp (-(m:ℝ) + 2*e) := by
  obtain ⟨⟨_,big,_⟩,lo,_⟩ := first
  obtain ⟨⟨_,big',z,near,heavy⟩,_,hi⟩ := last
  have p := (half_pos (Real.exp_pos _)).trans_le big
  have q := (half_pos (Real.exp_pos _)).trans_le big'
  have same : outerMass μ x n d ≤ Real.exp 1 * outerMass μ x m e := by
    rw [← Real.exp_log p,← Real.exp_log q,← Real.exp_add,Real.exp_le_exp]
    linarith only [lo,hi]
  have low : Real.exp (-(d:ℝ)/4 - 1) / 2 ≤ outerMass μ x m e := by
    rw [Real.exp_sub,div_right_comm,div_le_iff₀ (Real.exp_pos _),mul_comm (outerMass μ x m e)]
    exact big.trans same
  have large : 3 ≤ Real.exp (3*(d:ℝ)/4 - 1) := by
    have h : (4:ℝ) ≤ d := by exact_mod_cast hd
    linarith [Real.add_one_le_exp (3*(d:ℝ)/4 - 1)]
  have t := mul_le_mul_of_nonneg_right large (Real.exp_pos (-(d:ℝ))).le
  rw [← Real.exp_add,show 3*(d:ℝ)/4 - 1 + -(d:ℝ) = -(d:ℝ)/4 - 1 by ring] at t
  by_contra! h
  have sub : ball z (Real.exp (-(m:ℝ) - 8*e)) ⊆
      ball x (Real.exp (-(n:ℝ) + d - 1/2)) := by
    intro y hy
    have r : Real.exp (-(m:ℝ) - 8*e) ≤ Real.exp (-(m:ℝ) + 2*e) :=
      Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) e])
    apply mem_ball.mpr
    linarith only [mem_ball.mp hy,dist_triangle y z x,dist_comm z x,near,r,h]
  linarith only [low,t,heavy,(measureReal_mono sub).trans small,Real.exp_pos (-(d:ℝ))]

theorem last_in_group {x : X} {j : ℕ} {S : Set ℕ} {d : ℕ → ℕ} (ne : S.Nonempty)
    (large : ∀ n ∈ S, 4 ≤ d n) (group : ∀ n ∈ S, AtLevel μ x n (d n) j)
    (small : ∀ n ∈ S, μ.real (ball x (Real.exp (-(n:ℝ) + d n - 1/2))) ≤
      Real.exp (-(d n:ℝ))) :
    ∃ k ∈ S, ∀ i ∈ S, i ≤ k ∧ k ≤ i + 3*d k ∧ 9*k ≤ 10*i := by
  refine long_last ne (fun i hi => ⟨le_trans (by decide : 1 ≤ 4) (large i hi),
    (group i hi).1.1⟩) ?_
  exact fun i hi k hk _ => long_separation μ (large _ hi) (group _ hi) (group _ hk) (small _ hi)

/-- The near-pole mass estimate (99) before restricting and normalizing.
The chosen time can depend on the starting point. -/
theorem long_cells {A : Set X} (w : X) (j : ℕ)
    (witness : ∀ x ∈ A, ∃ n d : ℕ, 1 ≤ d ∧ AtLevel μ x n d j ∧
      dist x w ≤ Real.exp (-(n:ℝ) + 5*d)) :
    μ A ≤ ENNReal.ofReal (Real.exp (-(j:ℝ))) := by
  refine long_union_exp μ w ?_
  intro x hx
  obtain ⟨n,d,hd,⟨long,low,_⟩,dist⟩ := witness x hx
  refine ⟨n,d,hd,long.1,dist,?_⟩
  have p := (half_pos (Real.exp_pos _)).trans_le long.2.1
  have bound : outerMass μ x n d ≤ Real.exp (-(j:ℝ)) := by
    rw [← Real.exp_log p,Real.exp_le_exp]
    linarith
  have e := ENNReal.ofReal_le_ofReal bound
  unfold outerMass at e
  rw [ofReal_measureReal] at e
  exact e

end Matheron.Contact
