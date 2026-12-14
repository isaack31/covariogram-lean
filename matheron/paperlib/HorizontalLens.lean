import HorizontalWindow

open Set Module MeasureTheory
open scoped Pointwise
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

open Filter Metric
open scoped Topology
variable {D : Set Base} {r : Base → ℝ}

private theorem reverse_ball (R : ℝ) (g : Base → ℂ) (f : Test) :
    horizontal (closedBall 0 R) (fun v => g (-v)) f = horizontal (closedBall 0 R) g (-f) := by
  let : (volume : Measure Base).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  unfold horizontal
  rw [← integral_indicator measurableSet_closedBall,← integral_indicator measurableSet_closedBall,
      ← integral_neg_eq_self ((closedBall 0 R).indicator (fun v => Complex.exp ((-f) v) * g v)) volume]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : ‖x‖ ≤ R <;> simp [mem_closedBall,dist_zero_right,h]

/-- Cross multiplication for a single weight. -/
def MomentEven (D : Set Base) (r : Base → ℝ) (j : ℕ) : Prop :=
  ∀ f : Test, horizontal D (fun x => (r x : ℂ)^j) f * horizontal D (fun _ => 1) (-f) =
    horizontal D (fun x => (r x : ℂ)^j) (-f) * horizontal D (fun _ => 1) f

theorem TwoEven.first (h : TwoEven D r) : MomentEven D r 1 := fun f => h f 1 (by simp)

theorem MomentEven.window_even {j : ℕ} (h : MomentEven D r j) (k : IsCompact D) (b : Convex ℝ D)
    (c : ContinuousOn r D) (v : Base) :
    window D (fun x => (r x : ℂ)^j) v = window D (fun x => (r x : ℂ)^j) (-v) := by
  have kd : IsCompact (D-D) := by rw [sub_eq_add_neg];exact k.add k.neg
  obtain ⟨B,hB⟩ := kd.isBounded.subset_closedBall (0 : Base)
  let R := max B (‖v‖+1)
  have s : D-D ⊆ closedBall (0 : Base) R :=
    hB.trans (closedBall_subset_closedBall (le_max_left _ _))
  have cv : v ∈ interior (closedBall (0 : Base) R) :=
    ball_subset_interior_closedBall (by
      rw [mem_ball,dist_zero_right]
      exact lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))
  have l := isCompact_closedBall (0 : Base) R
  let u (x : Base) := (r x : ℂ)^j
  have cu : ContinuousOn u D := by unfold u;fun_prop
  have cw := window_continuous k b cu
  have cn := cw.comp continuous_neg
  let diff (x : Base) := window D u x - window D u (-x)
  have cd : Continuous diff := cw.sub cn
  have zero (f : Test) : horizontal (closedBall 0 R) diff f = 0 := by
    have d : horizontal (closedBall 0 R) diff f =
        horizontal (closedBall 0 R) (window D u) f -
          horizontal (closedBall 0 R) (fun x => window D u (-x)) f := by
      unfold horizontal diff
      simp_rw [mul_sub]
      exact integral_sub (tilted_integrable l (cw.continuousOn.integrableOn_compact l) f)
        (tilted_integrable l (cn.continuousOn.integrableOn_compact l) f)
    rw [d,reverse_ball,window_transform k cu l s,window_transform k cu l s,neg_neg]
    exact sub_eq_zero.mpr (h f)
  exact sub_eq_zero.mp (density_zero l (cd.continuousOn.integrableOn_compact l)
    zero cv cd.continuousAt)

/-- The selected moment agrees on every translated overlap, including
exceptional shifts. The variable on the right is read in the second copy. -/
theorem MomentEven.intersection {j : ℕ} (h : MomentEven D r j) (k : IsCompact D) (b : Convex ℝ D)
    (c : ContinuousOn r D) (v : Base) :
    (∫ x in D ∩ {y : Base | y-v ∈ D}, r x ^ j) =
      ∫ x in D ∩ {y : Base | y-v ∈ D}, r (x-v) ^ j := by
  let : (volume : Measure Base).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have ms (a : Base) : MeasurableSet {y : Base | y-a ∈ D} :=
    k.measurableSet.preimage (measurable_id.sub measurable_const)
  have e := h.window_even k b c v
  unfold window at e
  rw [setIntegral_indicator (ms v),setIntegral_indicator (ms (-v))] at e
  apply Complex.ofReal_injective
  simp only [← integral_complex_ofReal,Complex.ofReal_pow]
  refine e.trans ?_
  rw [← integral_indicator (k.measurableSet.inter (ms (-v))),
    ← integral_indicator (k.measurableSet.inter (ms v)),← integral_sub_right_eq_self _ v]
  apply integral_congr_ae
  filter_upwards with x
  by_cases a : x ∈ D <;> by_cases t : x-v ∈ D <;> simp [a,t]

theorem TwoEven.window_even (h : TwoEven D r) (k : IsCompact D) (b : Convex ℝ D)
    (c : ContinuousOn r D) (j : ℕ) (hj : j ∈ ({1,2} : Set ℕ)) (v : Base) :
    window D (fun x => (r x : ℂ)^j) v = window D (fun x => (r x : ℂ)^j) (-v) :=
  MomentEven.window_even (j := j) (fun f => h f j hj) k b c v

theorem TwoEven.intersection (h : TwoEven D r) (k : IsCompact D) (b : Convex ℝ D)
    (c : ContinuousOn r D) (j : ℕ) (hj : j ∈ ({1,2} : Set ℕ)) (v : Base) :
    (∫ x in D ∩ {y : Base | y-v ∈ D}, r x ^ j) =
      ∫ x in D ∩ {y : Base | y-v ∈ D}, r (x-v) ^ j :=
  MomentEven.intersection (j := j) (fun f => h f j hj) k b c v

end Matheron.Fibre.Modes.Horizontal
