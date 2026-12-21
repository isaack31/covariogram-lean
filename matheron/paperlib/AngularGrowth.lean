import AngularPatch
import AngularRadius

/-! A power bound on the angular measure at just one point gives
the chord bounds at every scale there. No regularity away from
this point, or lower density at neighbouring points, is used. -/
open Set MeasureTheory Metric
noncomputable section
namespace Matheron.Contact
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {x : X}

/-- One fixed dilation factor is enough. Its eighth power is the
exponent used by the chord profile estimates. -/
def LocalGrowth (μ : Measure X) (x : X) : Prop :=
  ∃ B > (1:ℝ), ∃ d > (0:ℝ), 0 < μ.real (ball x d) ∧
    ∀ r > (0:ℝ), r < d → μ.real (ball x (B*r)) ≤ B^8 * μ.real (ball x r)

omit [OpensMeasurableSpace X] in
theorem LocalGrowth.bound (growth : LocalGrowth μ x) :
    0 < μ.real univ ∧ ∃ A > (0:ℝ), ∀ r > (0:ℝ), ∀ T ≥ (1:ℝ),
      μ.real (ball x (T*r)) ≤ A * T^8 * μ.real (ball x r) := by
  obtain ⟨B,hB,d,hd,mass,step⟩ := growth
  have pB := zero_lt_one.trans hB
  let m (r : ℝ) := μ.real (ball x r)
  let F (r : ℝ) := m (min r d)
  have mono : Monotone m := fun _ _ h => measureReal_mono (ball_subset_ball h)
  have nz : 0 < μ.real univ := mass.trans_le (measureReal_mono (subset_univ _))
  let C := μ.real univ / m d
  have one : 1 ≤ C := (one_le_div mass).mpr (measureReal_mono (subset_univ _))
  have pC := zero_lt_one.trans_le one
  have cut (r : ℝ) : m r ≤ C * F r := by
    rcases le_total r d with h | h
    · rw [show F r = m r by simp [F,min_eq_left h]]
      exact le_mul_of_one_le_left measureReal_nonneg one
    rw [show F r = m d by simp [F,min_eq_right h],show C * m d = μ.real univ from div_mul_cancel₀ _ mass.ne']
    exact measureReal_mono (subset_univ _)
  have grow (r : ℝ) (hr : 0 < r) : F (B*r) ≤ B^8 * F r := by
    unfold F
    by_cases h : r < d
    · rw [min_eq_left h.le]
      exact (mono (min_le_left _ _)).trans (step r hr h)
    rw [min_eq_right (not_lt.mp h)]
    exact (mono (min_le_right _ _)).trans
      (le_mul_of_one_le_left measureReal_nonneg (one_le_pow₀ hB.le))
  refine ⟨nz,C*B^8,mul_pos pC (pow_pos pB _),fun r hr T hT => ?_⟩
  have powers (n : ℕ) : F (B^n*r) ≤ (B^n)^8 * F r := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc,mul_pow,mul_assoc]
      exact (grow _ (by positivity)).trans (mul_le_mul_of_nonneg_left ih (by positivity))
  obtain ⟨n,lo,hi⟩ := exists_nat_pow_near hT hB
  refine (cut _).trans ?_
  have bd := (mono (min_le_min (mul_le_mul_of_nonneg_right hi.le hr.le) le_rfl)).trans (powers (n+1))
  refine (mul_le_mul_of_nonneg_left bd pC.le).trans ?_
  rw [pow_succ' B n,mul_pow,← mul_assoc,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) lo 8)
    (by positivity)) (mono (min_le_left _ _)) measureReal_nonneg (by positivity)

theorem LocalGrowth.scales (growth : LocalGrowth μ x) :
    ∃ U > (0:ℝ), ∀ R ≥ (2:ℝ), ∀ s, GoodScale μ U R x s := by
  obtain ⟨mass,A,pA,bd⟩ := growth.bound
  refine ⟨A*2^8,by positivity,fun R hR s => ?_⟩
  have pos : 0 < R := by linarith
  obtain ⟨r,hr,l,h⟩ := balanced_radius μ mass x (Real.exp_pos (-s))
  refine ⟨r,_,hr,mul_div_cancel₀ _ hr.ne',l,h,fun T hT => ?_,?_⟩
  · have pt : 0 < T := by linarith
    refine (bd r hr T (by linarith)).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      l measureReal_nonneg (by positivity)
  have step := bd (r/R) (div_pos hr pos) (2*R) (by linarith)
  rw [show 2*R*(r/R) = 2*r by field_simp,mul_pow,← mul_assoc] at step
  exact (div_le_iff₀ (by positivity)).mpr (by
    rw [mul_comm (μ.real _)]
    exact h.trans ((measureReal_mono (closedBall_subset_ball (by linarith : r < 2*r))).trans step))

end Matheron.Contact
