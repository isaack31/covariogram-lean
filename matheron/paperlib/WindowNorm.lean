import WindowFrame

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal Pointwise
noncomputable section
namespace Matheron.Surface
open Tails
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "S" => sphere (0 : V) 1
local notation "P" => V × ℝ
variable {K : Set (EuclideanSpace ℝ (Fin n))}


variable {hK : Body K}
namespace BoundaryFrame
variable (B : BoundaryFrame hK)

def discrepancy (b : S → V) (v : V) (t : ℝ) (z : S × ℝ) : ℝ :=
  Exit.test K (t • v) (B.point z.1 - t • (z.2 • b z.1)) -
    if z.2 < |⟪B.dir z.1,v⟫| then 1 else 0

theorem measurable_exit (h : Body K) (a : V) : Measurable (Exit.test K a) := by
  have i : Measurable (Exit.unit K) :=
    measurable_const.indicator h.compact.measurableSet
  have d : Measurable (Exit.jump a (Exit.unit K)) := by
    unfold Exit.jump
    fun_prop
  unfold Exit.test
  fun_prop

theorem discrepancy_meas {b : S → V} (m : Measurable b) (v : V) (t : ℝ) :
    Measurable (B.discrepancy b v t) := by
  have a : Measurable (fun z : S × ℝ => |⟪B.dir z.1,v⟫|) :=
    (show Continuous (fun w : V => |⟪w,v⟫|) by fun_prop).measurable.comp
      (B.measurable_dir.comp measurable_fst)
  unfold discrepancy
  apply Measurable.sub
  · have r : Measurable (fun z : S × ℝ => B.point z.1 - t • (z.2 • b z.1)) := by
      fun_prop
    exact (measurable_exit hK (t • v)).comp r
  · exact Measurable.ite (measurableSet_lt measurable_snd a) measurable_const measurable_const

theorem discrepancy_bound (b : S → V) (v : V) (t : ℝ) (z : S × ℝ) :
    |B.discrepancy b v t z| ≤ 3 := by
  have u (x : V) : 0 ≤ Exit.unit K x ∧ Exit.unit K x ≤ 1 := by
    by_cases h : x ∈ K <;> simp [Exit.unit,h]
  have j (a x : V) : |Exit.jump a (Exit.unit K) x| ≤ 1 := by
    unfold Exit.jump
    exact abs_le.mpr ⟨by linarith [(u x).1,(u (x-a)).2],by linarith [(u x).2,(u (x-a)).1]⟩
  have e (a x : V) : |Exit.test K a x| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [j a x,j a (x+a)])
  unfold discrepancy
  refine (abs_sub _ _).trans (le_trans (add_le_add (e _ _) ?_) (show (2:ℝ)+1 ≤ 3 by norm_num))
  split <;> norm_num

/-- Mean-square convergence on every finite depth strip. It is enough
that the parametrizing ray has unit normal component almost everywhere. -/
theorem window_L2 {b : S → V} (m : Measurable b)
    (hb : ∀ᵐ u ∂B.law, ⟪B.dir u,b u⟫ = 1) (v : V) (R : ℝ) :
    Tendsto (fun t => ∫ z, B.discrepancy b v t z ^ 2
      ∂B.law.prod (volume.restrict (Ioo 0 R))) (𝓝[>] 0) (𝓝 0) := by
  let μ := B.law.prod (volume.restrict (Ioo 0 R))
  have he : (0:ℝ) = ∫ _z, (0:ℝ) ∂μ := by simp
  change Tendsto _ _ (𝓝 (0:ℝ))
  conv_rhs => rw [he]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 9)
    (Eventually.of_forall fun t => ((B.discrepancy_meas m v t).pow_const 2).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun z => ?_)
    (integrable_const _) ?_
  · rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq.mpr ((B.discrepancy_bound b v t z).trans (le_abs_self _))).trans_eq (by norm_num)
  · filter_upwards [B.window_ae b hb v R] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hz] with t ht
    simp [discrepancy,ht]

end BoundaryFrame

end Matheron.Surface
