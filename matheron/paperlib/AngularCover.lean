import AngularDates
import Mathlib.Algebra.Order.Floor.Ring

/-! A real slope chart turns the single-time estimate into a covering by
intervals. The cell width in the chart is a lower bound for the radius
in the angular metric. No measurability of a choice of centres is used. -/
open MeasureTheory Set
open scoped ENNReal
namespace Matheron.Contact
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

theorem chart_mass (μ : Measure X) (A : Set X) (x : X → ℝ) (w : ℝ)
    {R r : ℝ} (hr : 0 < r) {b : ℝ≥0∞}
    (chart : ∀ u ∈ A, ∀ v ∈ A, dist u v ≤ |x u - x v|)
    (close : ∀ u ∈ A, |x u - w| ≤ R)
    (small : ∀ u ∈ A, μ (Metric.ball u r) ≤ b) :
    μ A ≤ ENNReal.ofReal (2*R/r + 1) * b := by
  by_cases empty : A = ∅
  · simp [empty]
  have hR : 0 ≤ R := by
    obtain ⟨u,hu⟩ := Set.nonempty_iff_ne_empty.mpr empty
    exact (abs_nonneg _).trans (close u hu)
  let t (u : X) := (x u - w + R) / r
  let I := Finset.range (⌊2*R/r⌋₊+1)
  let E (i : ℕ) := {u ∈ A | ⌊t u⌋₊ = i}
  have sub : A ⊆ ⋃ i ∈ I, E i := by
    intro u hu
    refine mem_iUnion₂.mpr ⟨⌊t u⌋₊,Finset.mem_range.mpr (Nat.lt_succ_of_le ?_),hu,rfl⟩
    exact Nat.floor_mono (div_le_div_of_nonneg_right
      (by linarith only [(abs_le.mp (close u hu)).2]) hr.le)
  have size (i : ℕ) : μ (E i) ≤ b := by
    by_cases ne : (E i).Nonempty
    · obtain ⟨u,hu,iu⟩ := ne
      refine le_trans (measure_mono ?_) (small u hu)
      rintro v ⟨hv,iv⟩
      have interval (z : X) (hz : z ∈ A) (iz : ⌊t z⌋₊ = i) :
          (i:ℝ)*r ≤ x z - w + R ∧ x z - w + R < (i+1:ℝ)*r := by
        rw [← iz]
        exact ⟨(le_div_iff₀ hr).mp (Nat.floor_le (show 0 ≤ t z from
          div_nonneg (by linarith only [(abs_le.mp (close z hz)).1]) hr.le)),
          (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (t z))⟩
      exact (chart v hv u hu).trans_lt (abs_lt.mpr
        ⟨by linarith [interval u hu iu,interval v hv iv],by linarith [interval u hu iu,interval v hv iv]⟩)
    · simp [Set.not_nonempty_iff_eq_empty.mp ne]
  refine (measure_mono sub).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum (fun i _ => size i)).trans ?_))
  rw [Finset.sum_const,nsmul_eq_mul]
  have card : (I.card : ℝ) ≤ 2*R/r + 1 := by
    unfold I
    rw [Finset.card_range,Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  have h := ENNReal.ofReal_le_ofReal card
  rw [ENNReal.ofReal_natCast] at h
  exact mul_le_mul_of_nonneg_right h zero_le

/-- At one time the number of intervals grows like exp(4d/5), while
each occupied interval costs at most exp(-d). -/
theorem single_short (μ : Measure X) (A : Set X) (x : X → ℝ) (w : ℝ) (n d : ℕ)
    (chart : ∀ u ∈ A, ∀ v ∈ A, dist u v ≤ |x u - x v|)
    (close : ∀ u ∈ A, |x u - w| ≤ Real.exp (-(n:ℝ) + 9*d/5))
    (small : ∀ u ∈ A, μ (Metric.ball u (Real.exp (-(n:ℝ) + d - 1/2))) ≤
      ENNReal.ofReal (Real.exp (-(d:ℝ)))) :
    μ A ≤ ENNReal.ofReal ((2 * Real.exp (1/2) + 1) * Real.exp (-(d:ℝ)/5)) := by
  refine (chart_mass μ A x w (Real.exp_pos _) chart close small).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [add_mul,one_mul,div_mul_eq_mul_div,mul_assoc,← Real.exp_add]
  have e : Real.exp (-(n:ℝ) + 9*d/5 + -(d:ℝ)) / Real.exp (-(n:ℝ) + d - 1/2) =
      Real.exp (1/2) * Real.exp (-(d:ℝ)/5) := by
    rw [← Real.exp_sub,← Real.exp_add]
    congr 1
    ring
  rw [mul_div_assoc,e,add_mul,one_mul,mul_assoc]
  exact add_le_add le_rfl (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) d]))

/-- Estimate (98) from the geometric ball tests. The constant depends on
the total mass bound M, and is independent of the pole and the time. -/
theorem short_cost (μ : Measure X) [IsFiniteMeasure μ] (A B : ℕ → Set X)
    (x : X → ℝ) (w : ℝ) (d : ℕ) {M : ℝ} (hm : 1 ≤ M) (h0 : μ.real (B 0) ≤ M)
    (dec : Antitone B)
    (chart : ∀ n, ∀ u ∈ A n, ∀ v ∈ A n, dist u v ≤ |x u - x v|)
    (close : ∀ n, ∀ u ∈ A n, |x u - w| ≤ Real.exp (-(n:ℝ) + 9*d/5))
    (small : ∀ n, ∀ u ∈ A n, μ (Metric.ball u (Real.exp (-(n:ℝ) + d - 1/2))) ≤
      ENNReal.ofReal (Real.exp (-(d:ℝ))))
    (late : ∀ n, 30*d ≤ n → ∀ u ∈ A n, u ∈ B (n-20*d) ∧
      (Real.exp (-(d:ℝ)/4) ≤ μ.real (B (n-20*d)) →
       μ.real (B (n+20*d)) ≤ 19/20 * μ.real (B (n-20*d)))) :
    μ (⋃ n, A n) ≤ ENNReal.ofReal ((1 + (230 + 800*(Real.log M + Real.log 2)) *
      (2 * Real.exp (1/2) + 1)) * ((d:ℝ)+1)^2 * Real.exp (-(d:ℝ)/5)) := by
  refine (short_union μ A B dec d hm h0
    (fun n => single_short μ (A n) x w n d (chart n) (close n) (small n)) late).trans ?_
  have hM := Real.log_nonneg hm
  have two := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  let k := Real.log M + Real.log 2
  have kp : 0 ≤ k := add_nonneg hM two
  have dp : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
  have bound : 30*d + 800*d*(k + d/4) ≤ (230 + 800*k) * ((d:ℝ)+1)^2 := by
    nlinarith only [dp,kp,mul_nonneg kp dp,mul_nonneg kp (sq_nonneg (d:ℝ)),sq_nonneg (d:ℝ)]
  have first : Real.exp (-(d:ℝ)/4) ≤ ((d:ℝ)+1)^2 * Real.exp (-(d:ℝ)/5) :=
    (Real.exp_le_exp.mpr (by linarith : -(d:ℝ)/4 ≤ -(d:ℝ)/5)).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le (by nlinarith))
  refine le_trans (add_le_add first (mul_le_mul_of_nonneg_right bound (by positivity))) ?_
  unfold k
  exact le_of_eq (by ring)

end Matheron.Contact
