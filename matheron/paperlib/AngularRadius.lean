import AngularAnchor
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! The angular threshold is well-defined even when a sphere carries mass. -/
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology
namespace Matheron.Contact
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable (μ : Measure X) [IsFiniteMeasure μ]

/-- At the crossing, a boundary atom may be counted only in part. -/
theorem balanced_radius (mass : 0 < μ.real univ) (y : X) {h : ℝ} (hh : 0 < h) :
    ∃ r : ℝ, 0 < r ∧ μ.real (ball y r) ≤ h / r ∧ h / r ≤ μ.real (closedBall y r) := by
  let S := {s : ℝ | 0 < s ∧ h ≤ s * μ.real (closedBall y s)}
  have ne : S.Nonempty := by
    obtain ⟨n,hn⟩ : ∃ n : ℕ, μ (ball y n) ≠ 0 := by
      by_contra! no
      have zero := measure_iUnion_null no
      rw [iUnion_ball_nat] at zero
      simp [measureReal_def,zero] at mass
    have m : 0 < μ.real (ball y n) :=
      ENNReal.toReal_pos hn (measure_ne_top _ _)
    let t := max (n : ℝ) (h / μ.real (ball y n))
    have ht : 0 < t := lt_of_lt_of_le (div_pos hh m) (le_max_right _ _)
    refine ⟨t,ht,le_trans ((div_le_iff₀ m).mp (le_max_right (n : ℝ) _)) ?_⟩
    exact mul_le_mul_of_nonneg_left (measureReal_mono
      ((ball_subset_ball (show (n : ℝ) ≤ t from le_max_left _ _)).trans ball_subset_closedBall)) ht.le
  let r := sInf S
  have lower : ∀ s ∈ S, h / μ.real univ ≤ s := fun s hs =>
    (div_le_iff₀ mass).mpr (hs.2.trans (mul_le_mul_of_nonneg_left
      (measureReal_mono (subset_univ _)) hs.1.le))
  have hr : 0 < r := (div_pos hh mass).trans_le (le_csInf ne lower)
  refine ⟨r,hr,?_,?_⟩
  · obtain ⟨u,mono,small,lim⟩ := exists_seq_strictMono_tendsto r
    have eq : (⋃ n, closedBall y (u n)) = ball y r := by
      ext z
      simp only [mem_iUnion,mem_closedBall,mem_ball]
      exact ⟨fun ⟨n,hn⟩ => hn.trans_lt (small n),fun hz =>
        (lim.eventually (lt_mem_nhds hz)).exists.imp fun _ he => le_of_lt he⟩
    have m := tendsto_measure_iUnion_atTop (μ := μ) (s := fun n => closedBall y (u n))
      (fun _ _ hle => closedBall_subset_closedBall (mono.monotone hle))
    rw [eq] at m
    rw [le_div_iff₀ hr,mul_comm]
    apply le_of_tendsto (lim.mul ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp m))
    filter_upwards [lim.eventually (lt_mem_nhds hr)] with n hn
    by_contra! bad
    exact (small n).not_ge (csInf_le (show BddBelow S from ⟨_,lower⟩) ⟨hn,bad.le⟩)
  · obtain ⟨u,anti,big,lim⟩ := exists_seq_strictAnti_tendsto r
    have eq : (⋂ n, closedBall y (u n)) = closedBall y r := by
      ext z
      simp only [mem_iInter,mem_closedBall]
      exact ⟨fun hz => ge_of_tendsto lim (Eventually.of_forall hz),
        fun hz n => hz.trans (big n).le⟩
    have m := tendsto_measure_iInter_atTop (μ := μ) (s := fun n => closedBall y (u n))
      (fun _ => isClosed_closedBall.measurableSet.nullMeasurableSet)
      (fun _ _ hle => closedBall_subset_closedBall (anti.antitone hle))
      ⟨0,measure_ne_top _ _⟩
    rw [eq] at m
    rw [div_le_iff₀ hr,mul_comm]
    apply ge_of_tendsto (lim.mul ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp m))
    refine Eventually.of_forall fun n => ?_
    obtain ⟨s,hs,lt⟩ := exists_lt_of_csInf_lt ne (big n)
    exact hs.2.trans (mul_le_mul lt.le
      (measureReal_mono (closedBall_subset_closedBall lt.le)) measureReal_nonneg
      (hr.trans (big n)).le)

omit [OpensMeasurableSpace X] in
/-- At fixed mass parameter the radii move by at most the distance
between centres. In particular two choices at one centre agree. -/
theorem radius_dist {x y : X} {r s h : ℝ} (hh : 0 < h) (hr : 0 < r) (hs : 0 < s)
    (xr : μ.real (ball x r) ≤ h / r) (xc : h / r ≤ μ.real (closedBall x r))
    (ys : μ.real (ball y s) ≤ h / s) (yc : h / s ≤ μ.real (closedBall y s)) :
    dist r s ≤ dist x y := by
  have bound {x y : X} {r s : ℝ} (hs : 0 < s)
      (lo : h / s ≤ μ.real (closedBall y s)) (hi : μ.real (ball x r) ≤ h / r) :
      r - s ≤ dist x y := by
    by_contra! bad
    have sub : closedBall y s ⊆ ball x r := by
      intro z hz
      apply mem_ball.mpr
      exact (dist_triangle z y x).trans_lt (by
        rw [dist_comm y x]
        linarith [mem_closedBall.mp hz])
    exact (div_lt_div_of_pos_left hh hs (show s < r by linarith [dist_nonneg (x := x) (y := y)])).not_ge
      (lo.trans ((measureReal_mono sub).trans hi))
  rw [Real.dist_eq,abs_le]
  have rev := bound hr xc ys
  rw [dist_comm y x] at rev
  exact ⟨by linarith, bound hs yc xr⟩

/-- A single centre works throughout the window, with a radius at each time. -/
theorem long_window {F : Set X} (x : X → ℝ)
    (chart : ∀ u ∈ F, ∀ v ∈ F, dist u v ≤ |x u - x v| ∧ |x u - x v| ≤ 2 * dist u v)
    {p : X} (hp : p ∈ F) {n d j : ℕ} (hd : 4 ≤ d) (cell : AtLevel μ p n d j)
    (finite : μ.real univ ≤ Real.exp (4*(d:ℝ)))
    (loss : μ.real (ball p (Real.exp (-(n:ℝ)+10*d)) \ F) ≤ outerMass μ p n d / 4) :
    ∃ y ∈ F, |x p - x y| ≤ 4 * Real.exp (-(n:ℝ)+2*d) ∧
      ∀ t : ℝ, |t - n| ≤ 4*d → ∃ r : ℝ, 0 < r ∧
        μ.real (ball y r) ≤ Real.exp (-t) / r ∧ Real.exp (-t) / r ≤ μ.real (closedBall y r) ∧
        ∀ U : ℝ, 2 ≤ U →
          μ.real (ball y (U*r)) ≤ U*(Real.exp (-t) / r) ∧
          (Real.exp (-t) / r)/(32*U^2) ≤ μ.real (ball y (r/U)) := by
  obtain ⟨y,hy,near,test⟩ := long_anchor μ x chart hp hd cell finite loss
  have mass : 0 < μ.real univ := by
    have big : 0 < outerMass μ p n d := (half_pos (Real.exp_pos _)).trans_le cell.1.2.1
    exact big.trans_le (measureReal_mono (subset_univ _))
  refine ⟨y,hy,near,fun t ht => ?_⟩
  obtain ⟨r,hr,l,u⟩ := balanced_radius μ mass y (Real.exp_pos (-t))
  exact ⟨r,hr,l,u,test t r _ ht hr (mul_div_cancel₀ _ hr.ne') l u⟩

omit [OpensMeasurableSpace X] in
/-- Last crossing of a quadratic lower bound. Monotonicity suffices
to include the supremum, even at a jump of the ball mass. -/
theorem quadratic_ball (x : X) {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (start : c * r^2 ≤ μ.real (closedBall x r)) :
    ∃ ρ : ℝ, r ≤ ρ ∧ c * ρ^2 ≤ μ.real (closedBall x ρ) ∧
      ∀ U : ℝ, 1 ≤ U → μ.real (closedBall x (U*ρ)) ≤ U^2 * μ.real (closedBall x ρ) := by
  let m (s : ℝ) := μ.real (closedBall x s)
  have mono : Monotone m := fun _ _ le => measureReal_mono (closedBall_subset_closedBall le)
  let S := {s : ℝ | r ≤ s ∧ c * s^2 ≤ m s}
  have ne : S.Nonempty := ⟨r,le_rfl,start⟩
  have bound {s M : ℝ} (hs : s ∈ S) (up : m s ≤ M) : s ≤ Real.sqrt (M / c) :=
    Real.le_sqrt_of_sq_le ((le_div_iff₀ hc).mpr (by rw [mul_comm]; exact hs.2.trans up))
  have bd : BddAbove S :=
    ⟨Real.sqrt (μ.real univ / c),fun _ hs => bound hs (measureReal_mono (subset_univ _))⟩
  let ρ := sSup S
  have le : r ≤ ρ := le_csSup bd ⟨le_rfl,start⟩
  have pos := hr.trans_le le
  have hit : c * ρ^2 ≤ m ρ := by
    rw [mul_comm,← le_div_iff₀ hc]
    exact (Real.le_sqrt pos.le (div_nonneg measureReal_nonneg hc.le)).mp
      (csSup_le ne fun _ hs => bound hs (mono (le_csSup bd hs)))
  refine ⟨ρ,le,hit,fun U hu => ?_⟩
  rcases hu.eq_or_lt with eq | gt
  · simp [← eq]
  have lt : ρ < U * ρ := lt_mul_of_one_lt_left pos gt
  have stop : m (U * ρ) < c * (U * ρ)^2 :=
    lt_of_not_ge fun bad => lt.not_ge (le_csSup bd ⟨le.trans lt.le,bad⟩)
  rw [mul_pow,mul_left_comm] at stop
  exact stop.le.trans (mul_le_mul_of_nonneg_left hit (sq_nonneg _))

end Matheron.Contact
