import AngularCount
import AngularGroup

/-! No hypothesis about the absence of atoms away from the chosen
compact set is needed to discard bounded levels. -/
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology
noncomputable section
namespace Matheron.Contact

theorem uniform_small_balls {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {F : Set X} (k : IsCompact F) (atom : ∀ x ∈ F, μ {x} = 0)
    {η : ℝ} (he : 0 < η) :
    ∃ δ > 0, ∀ x ∈ F, μ.real (closedBall x δ) < η := by
  obtain ⟨u,anti,pos,lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  by_contra! bad
  choose x hx large using fun n => bad (u n) (pos n)
  obtain ⟨y,hy,φ,mono,conv⟩ := k.tendsto_subseq hx
  have eq : (⋂ n, closedBall y (u n)) = {y} := by
    ext z
    simp only [mem_iInter,mem_closedBall,mem_singleton_iff]
    constructor
    · intro hz
      exact dist_eq_zero.mp (le_antisymm
        (ge_of_tendsto lim (Eventually.of_forall hz)) dist_nonneg)
    · rintro rfl n
      exact (dist_self _).le.trans (pos n).le
  have m := tendsto_measure_iInter_atTop
    (μ := μ) (s := fun n => closedBall y (u n))
    (fun _ => isClosed_closedBall.measurableSet.nullMeasurableSet)
    (fun _ _ h => closedBall_subset_closedBall (anti.antitone h))
    ⟨0,measure_ne_top _ _⟩
  rw [eq,atom y hy] at m
  have l := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp m
  rw [ENNReal.toReal_zero] at l
  obtain ⟨n,small⟩ := (l.eventually (gt_mem_nhds he)).exists
  have p := half_pos (pos n)
  obtain ⟨j,hj,bj⟩ := ((lim.comp mono.tendsto_atTop).eventually
    (gt_mem_nhds p) |>.and (conv.eventually (ball_mem_nhds y p))).exists
  apply (large (φ j)).not_gt
  refine lt_of_le_of_lt (measureReal_mono ?_) small
  intro z hz
  apply mem_closedBall.mpr
  refine (dist_triangle z (x (φ j)) y).trans ?_
  change u (φ j) < u n / 2 at hj
  change dist (x (φ j)) y < u n / 2 at bj
  linarith [mem_closedBall.mp hz]

theorem uniform_small_levels {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {F : Set X} (k : IsCompact F) (atom : ∀ x ∈ F, μ {x} = 0) (J : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x ∈ F,
      (∀ T : RadiusTrack μ x, (J : ℝ) < T.index ((n : ℝ) + 1/2)) ∧
      (∀ d j : ℕ, AtLevel μ x n d j → J ≤ j) := by
  obtain ⟨δ,pδ,bd⟩ := uniform_small_balls μ k atom (Real.exp_pos (-(J : ℝ)))
  obtain ⟨N,hN⟩ := exists_nat_gt (2 * ((J : ℝ) - Real.log δ))
  refine ⟨N,fun n hn x hx => ?_⟩
  have large := hN.trans_le (Nat.cast_le.mpr hn)
  have nn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have jj : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  constructor
  · intro T
    let s := (n : ℝ) + 1/2
    change (J : ℝ) < -Real.log (T.l s)
    by_contra! h
    have low : Real.exp (-(J : ℝ)) ≤ T.l s := by
      rw [← Real.exp_log (T.mass s),Real.exp_le_exp]
      linarith
    have rad : T.r s ≤ δ := by
      apply le_of_mul_le_mul_right _ (Real.exp_pos (-(J : ℝ)))
      refine (mul_le_mul_of_nonneg_left low (T.pos s).le).trans ?_
      rw [T.scale,← Real.exp_log pδ,← Real.exp_add,Real.exp_le_exp]
      unfold s
      linarith
    exact (bd x hx).not_ge (low.trans ((T.upper s).trans
      (measureReal_mono (closedBall_subset_closedBall rad))))
  · intro d j h
    have scale : 30 * (d : ℝ) ≤ n := by exact_mod_cast h.1.1
    have rad : Real.exp (-(n : ℝ) + 10*d) ≤ δ := by
      rw [← Real.exp_log pδ,Real.exp_le_exp]
      linarith
    have p : 0 < outerMass μ x n d := (half_pos (Real.exp_pos _)).trans_le h.1.2.1
    have m : outerMass μ x n d < Real.exp (-(J : ℝ)) :=
      lt_of_le_of_lt (measureReal_mono
        (ball_subset_closedBall.trans (closedBall_subset_closedBall rad))) (bd x hx)
    rw [← Real.exp_log p,Real.exp_lt_exp] at m
    have lt : (J : ℝ) < (j : ℝ) + 1 := by linarith only [m,h.2.2]
    have : J < j + 1 := by exact_mod_cast lt
    omega

end Matheron.Contact
