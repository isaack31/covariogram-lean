import AngularCover

/-! The dichotomy of cells at a fixed mass scale. All tests are made
before restricting and normalizing the angular measure. -/
open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace Matheron.Contact
variable {X : Type*} [PseudoMetricSpace X]

theorem short_balls (x w : X) (n d : ℝ) (hd : 1 ≤ d)
    (close : dist x w ≤ Real.exp (-n + 9*d/5)) :
    dist x w ≤ Real.exp (-n+2*d) ∧
    ball w (Real.exp (-n-20*d)) ⊆ ball x (Real.exp (-n+10*d)) ∧
    ball x (Real.exp (-n+10*d)) ⊆ ball w (Real.exp (-n+20*d)) ∧
    ball w (Real.exp (-n-20*d)) ⊆ ball w (Real.exp (-n-8*d)) := by
  have step (a b c : ℝ) (ac : a + 1 ≤ c) (bc : b + 1 ≤ c) :
      Real.exp a + Real.exp b ≤ Real.exp c := by
    calc
      _ ≤ Real.exp (c-1) + Real.exp (c-1) := add_le_add
        (Real.exp_le_exp.mpr (by linarith)) (Real.exp_le_exp.mpr (by linarith))
      _ ≤ Real.exp 1 * Real.exp (c-1) := by
        rw [← two_mul]
        exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le
      _ = Real.exp c := by rw [← Real.exp_add]; congr 1; linarith
  refine ⟨close.trans (Real.exp_le_exp.mpr (by linarith)),?_,?_,?_⟩
  · intro y hy
    rw [mem_ball] at hy ⊢
    exact (dist_triangle y w x).trans_lt ((add_lt_add_of_lt_of_le hy
      ((dist_comm w x).trans_le close)).trans_le (step _ _ _ (by linarith) (by linarith)))
  · intro y hy
    rw [mem_ball] at hy ⊢
    exact (dist_triangle y x w).trans_lt ((add_lt_add_of_lt_of_le hy close).trans_le
      (step _ _ _ (by linarith) (by linarith)))
  · exact ball_subset_ball (Real.exp_le_exp.mpr (by linarith))

variable [MeasurableSpace X] (μ : Measure X)

def outerMass (x : X) (n d : ℕ) : ℝ :=
  μ.real (ball x (Real.exp (-(n:ℝ) + 10*d)))

def LongCell (x : X) (n d : ℕ) : Prop :=
  30*d ≤ n ∧ Real.exp (-(d:ℝ)/4) / 2 ≤ outerMass μ x n d ∧
  ∃ z, dist x z ≤ Real.exp (-(n:ℝ)+2*d) ∧
    9/10 * outerMass μ x n d < μ.real (ball z (Real.exp (-(n:ℝ)-8*d)))

variable [IsFiniteMeasure μ]

/-- At a late short cell, the two concentric masses necessarily have a
relative drop if the larger one is above the truncation threshold. -/
theorem short_drop {x w : X} {n d : ℕ} (hd : 1 ≤ d) (hn : 30*d ≤ n)
    (close : dist x w ≤ Real.exp (-(n:ℝ) + 9*d/5)) (short : ¬ LongCell μ x n d) :
    x ∈ ball w (Real.exp (-((n-20*d:ℕ):ℝ))) ∧
    (Real.exp (-(d:ℝ)/4) ≤ μ.real (ball w (Real.exp (-((n-20*d:ℕ):ℝ)))) →
    μ.real (ball w (Real.exp (-((n+20*d:ℕ):ℝ)))) ≤
      19/20 * μ.real (ball w (Real.exp (-((n-20*d:ℕ):ℝ))))) := by
  obtain ⟨hw,iu,uo,ic⟩ := short_balls x w n d (by exact_mod_cast hd) close
  rw [Nat.cast_sub (show 20*d ≤ n by omega)]
  push_cast
  rw [show -((n:ℝ) - 20*d) = -(n:ℝ)+20*d by ring,
    show -((n:ℝ) + 20*d) = -(n:ℝ)-20*d by ring]
  refine ⟨uo (mem_ball_self (Real.exp_pos _)),?_⟩
  intro big
  by_contra! h
  apply short
  refine ⟨hn,?_,w,hw,?_⟩
  · unfold outerMass
    linarith only [Real.exp_pos (-(d:ℝ)/4),big,h,measureReal_mono (μ := μ) iu]
  · unfold outerMass
    linarith only [Real.exp_pos (-(d:ℝ)/4),big,h,measureReal_mono (μ := μ) uo,
      measureReal_mono (μ := μ) ic]

/-- The uniform short-time estimate with the actual long-cell test.
The three radius bounds come from the slope chart and the mass scale. -/
theorem short_cells (A : ℕ → Set X) (x : X → ℝ) (w : ℝ) (w₀ : X)
    (d : ℕ) (hd : 1 ≤ d) {M : ℝ} (hm : 1 ≤ M) (h0 : μ.real univ ≤ M)
    (chart : ∀ n, ∀ u ∈ A n, ∀ v ∈ A n, dist u v ≤ |x u - x v|)
    (pole : ∀ n, ∀ u ∈ A n, dist u w₀ ≤ |x u - w|)
    (close : ∀ n, ∀ u ∈ A n, |x u - w| ≤ Real.exp (-(n:ℝ) + 9*d/5))
    (small : ∀ n, ∀ u ∈ A n, μ (ball u (Real.exp (-(n:ℝ) + d - 1/2))) ≤
      ENNReal.ofReal (Real.exp (-(d:ℝ))))
    (short : ∀ n, ∀ u ∈ A n, ¬ LongCell μ u n d) :
    μ (⋃ n, A n) ≤ ENNReal.ofReal ((1 + (230 + 800*(Real.log M + Real.log 2)) *
      (2 * Real.exp (1/2) + 1)) * ((d:ℝ)+1)^2 * Real.exp (-(d:ℝ)/5)) := by
  let B (n : ℕ) := ball w₀ (Real.exp (-(n:ℝ)))
  have dec : Antitone B := fun _ _ h =>
    ball_subset_ball (Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr h)))
  refine short_cost μ A B x w d hm ((measureReal_mono (subset_univ _)).trans h0)
    dec chart close small ?_
  exact fun n hn u hu => short_drop μ hd hn ((pole n u hu).trans (close n u hu)) (short n u hu)

end Matheron.Contact
