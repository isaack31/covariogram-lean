import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The sign of a local mass imbalance is inherited by almost all
common one-sided ratios. The comparison on subsets of a measurable set
is never applied directly to an interval leaving that set. -/
open Set MeasureTheory Filter Metric
open scoped ENNReal Topology
noncomputable section
namespace Matheron.Contact.Facet

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {C : Set ℝ}
    {x a : ℝ} {θ : ℝ≥0∞}

def OpenRatio (μ ν : Measure ℝ) (x a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 x,
    |ν.real (Ioo x y) - a * μ.real (Ioo x y)| ≤ ε * μ.real (Ioo x y) ∧
    |ν.real (Ioo y x) - a * μ.real (Ioo y x)| ≤ ε * μ.real (Ioo y x)

private theorem open_sum (μ : Measure ℝ) [IsFiniteMeasure μ] (atom : μ {x} = 0)
    {r : ℝ} (pr : 0 < r) :
    μ.real (ball x r) = μ.real (Ioo (x-r) x) + μ.real (Ioo x (x+r)) := by
  have eq : ball x r = (Ioo (x-r) x ∪ Ioo x (x+r)) ∪ {x} := by
    ext z
    rw [mem_ball,Real.dist_eq,abs_lt]
    simp only [mem_union,mem_singleton_iff,mem_Ioo]
    constructor
    · intro hz
      rcases lt_trichotomy z x with h|h|h
      · exact .inl (.inl ⟨by linarith,h⟩)
      · exact .inr h
      · exact .inl (.inr ⟨h,by linarith⟩)
    · rintro ((h|h)|h) <;> constructor <;> linarith
  have d : Disjoint (Ioo (x-r) x) (Ioo x (x+r)) :=
    disjoint_left.mpr fun _ l r => l.2.not_ge r.1.le
  have e : μ (Ioo (x-r) x ∪ Ioo x (x+r) ∪ {x}) = μ (Ioo (x-r) x ∪ Ioo x (x+r)) :=
    le_antisymm ((measure_union_le _ _).trans (by rw [atom,add_zero])) (measure_mono subset_union_left)
  simp only [measureReal_def]
  rw [eq,e,measure_union d measurableSet_Ioo,
    ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]

private theorem ball_limit (μ : Measure ℝ) [IsFiniteMeasure μ]
    {u : ℕ → ℝ} {r : ℝ} (big : ∀ i, r < u i) (anti : StrictAnti u)
    (lim : Tendsto u atTop (𝓝 r)) :
    Tendsto (fun i => μ.real (ball x (u i))) atTop (𝓝 (μ.real (closedBall x r))) := by
  have eq : (⋂ i, ball x (u i)) = closedBall x r := by
    ext z
    simp only [mem_iInter,mem_closedBall,mem_ball]
    exact ⟨fun hz => ge_of_tendsto lim (Eventually.of_forall fun i => (hz i).le),
      fun hz i => hz.trans_lt (big i)⟩
  have m := tendsto_measure_iInter_atTop (μ := μ) (s := fun i => ball x (u i))
    (fun _ => isOpen_ball.measurableSet.nullMeasurableSet)
    (fun _ _ hle => ball_subset_ball (anti.antitone hle)) ⟨0,measure_ne_top _ _⟩
  rw [eq] at m
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp m

private theorem close_lower (ratio : OpenRatio μ ν x a)
    (atom : μ {x} = 0) (atom' : ν {x} = 0) {b : ℝ} (lt : b < a) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), b * μ.real (closedBall x r) ≤ ν.real (closedBall x r) := by
  obtain ⟨δ,pδ,h⟩ := Metric.eventually_nhds_iff.mp (ratio (a-b) (sub_pos.mpr lt))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pδ)] with r pr hr
  obtain ⟨u,anti,big,lim⟩ := exists_seq_strictAnti_tendsto r
  refine le_of_tendsto_of_tendsto ((ball_limit μ big anti lim).const_mul b)
    (ball_limit ν big anti lim) ?_
  filter_upwards [lim.eventually (gt_mem_nhds hr)] with i hi
  have pos := lt_trans (show 0 < r from pr) (big i)
  rw [open_sum μ atom pos,open_sum ν atom' pos]
  have dl : dist (x-u i) x < δ := by
    rwa [Real.dist_eq,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos pos]
  have dr : dist (x+u i) x < δ := by
    rwa [Real.dist_eq,add_sub_cancel_left,abs_of_pos pos]
  linarith only [(abs_le.mp (h dl).2).1,(abs_le.mp (h dr).1).1]

/-- Domination on subsets controls the coefficient of every open
interval ratio at almost every nonatomic point of the set. -/
theorem ae_ratio_le (m : MeasurableSet C) (ht : θ ≠ ∞)
    (deficit : ∀ T ⊆ C, MeasurableSet T → ν T ≤ θ * μ T) :
    ∀ᵐ x ∂μ.restrict C, μ {x} = 0 → ν {x} = 0 → ∀ a, OpenRatio μ ν x a → a ≤ θ.toReal := by
  let combined := μ + ν
  have dominated : μ.restrict C ≤ combined.restrict C :=
    Measure.restrict_mono le_rfl (Measure.le_add_right le_rfl)
  filter_upwards [ae_mono dominated (Besicovitch.ae_tendsto_measure_inter_div combined C)] with x L
  intro z w a ratio
  by_contra! h
  let b := (a+θ.toReal)/2
  have lt : θ.toReal < b := by unfold b; linarith
  have pb := ENNReal.toReal_nonneg.trans_lt lt
  have t : Tendsto (fun r => combined.real (C ∩ closedBall x r) / combined.real (closedBall x r))
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa only [Function.comp_def,measureReal_def,ENNReal.toReal_div,ENNReal.toReal_one] using
      ((ENNReal.tendsto_toReal (by simp : (1:ℝ≥0∞) ≠ ∞)).comp L)
  have pk : 0 < (1:ℝ)+b := by positivity
  have q : (1+θ.toReal)/(1+b) < 1 := (div_lt_one pk).mpr (by linarith)
  obtain ⟨r,rr,lo⟩ := ((t.eventually (lt_mem_nhds q)).and
    (close_lower ratio z w (by unfold b; linarith : b < a))).exists
  let B := closedBall x r
  let T := C ∩ B
  have dr := ENNReal.toReal_mono (ENNReal.mul_ne_top ht (measure_ne_top μ _))
    (deficit T inter_subset_left (m.inter isClosed_closedBall.measurableSet))
  rw [ENNReal.toReal_mul] at dr
  have sub : μ.real T ≤ μ.real B := measureReal_mono inter_subset_right
  have add (A : Set ℝ) : combined.real A = μ.real A + ν.real A := by
    simp only [combined,measureReal_def,add_apply,
      ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top ν _)]
  have up : combined.real T ≤ (1+θ.toReal) * μ.real B := by
    rw [add]
    exact (add_le_add sub (dr.trans (mul_le_mul_of_nonneg_left sub ENNReal.toReal_nonneg))).trans_eq
      (by ring)
  have low : (1+b) * μ.real B ≤ combined.real B := by
    rw [add,add_mul,one_mul]
    exact add_le_add le_rfl lo
  change (1+θ.toReal)/(1+b) < combined.real T / combined.real B at rr
  have pt : 0 < 1+θ.toReal := by positivity
  rcases (measureReal_nonneg (μ := combined) (s := B)).eq_or_lt with e|p
  · rw [← e,div_zero] at rr
    exact (div_pos pt pk).not_gt rr
  have rel := (div_lt_div_iff₀ pk p).mp rr
  linarith only [rel,mul_le_mul_of_nonneg_right up pk.le,mul_le_mul_of_nonneg_left low pt.le]

theorem ae_strict_ratio (m : MeasurableSet C) (ht : θ < 1)
    (deficit : ∀ T ⊆ C, MeasurableSet T → ν T ≤ θ * μ T) :
    ∀ᵐ x ∂μ.restrict C, μ {x} = 0 → ν {x} = 0 → ∀ a, OpenRatio μ ν x a → a < 1 := by
  have fin : θ ≠ ∞ := ne_top_of_lt (ht.trans_le le_top)
  have th := (ENNReal.toReal_lt_toReal fin ENNReal.one_ne_top).mpr ht
  rw [ENNReal.toReal_one] at th
  filter_upwards [ae_ratio_le m fin deficit] with x hx
  intro z w a ratio
  exact (hx z w a ratio).trans_lt th

/-- On a ν-null set the coefficient is zero at μ-almost every
nonatomic point. The null set need not be measurable. -/
theorem ae_ratio_zero_of_null {Z : Set ℝ} (null : ν Z = 0) :
    ∀ᵐ x ∂μ, x ∈ Z → μ {x} = 0 → ∀ a, 0 ≤ a → OpenRatio μ ν x a → a = 0 := by
  obtain ⟨S,sub,m,z⟩ := exists_measurable_superset_of_null null
  have deficit : ∀ T ⊆ S, MeasurableSet T → ν T ≤ (0:ℝ≥0∞) * μ T := by
    intro T inc _
    exact (measure_mono_null inc z).le.trans bot_le
  have bound := ae_ratio_le m ENNReal.zero_ne_top deficit
  filter_upwards [(ae_restrict_iff' m).mp bound] with x hx
  intro hz atom a pos ratio
  have atom' : ν {x} = 0 := measure_mono_null (singleton_subset_iff.mpr hz) null
  have le := hx (sub hz) atom atom' a ratio
  rw [ENNReal.toReal_zero] at le
  exact le_antisymm le pos

/-- In particular, any almost-everywhere condition for the opposite
measure holds at almost every nonatomic centre of positive ratio. -/
theorem ae_open_ratio_transfer {P : ℝ → Prop} (good : ∀ᵐ x ∂ν, P x) :
    ∀ᵐ x ∂μ, μ {x} = 0 → ∀ a, 0 < a → OpenRatio μ ν x a → P x := by
  filter_upwards [ae_ratio_zero_of_null (μ := μ) (ae_iff.mp good)] with x hx
  intro atom a pos ratio
  by_contra bad
  exact pos.ne' (hx bad atom a pos.le ratio)

end Matheron.Contact.Facet
