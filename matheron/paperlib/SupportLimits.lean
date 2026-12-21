import SupportContact

/-! At very large positive or negative slopes an upper contact
approaches the corresponding end of the horizontal projection. -/
open Set MeasureTheory Filter
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Profile
local notation "P" => ℝ × ℝ
variable {K : Set P} {R : ℝ}

theorem Width.right_limit (k : Width K R) : Tendsto (absc K) atTop (𝓝 R) := by
  obtain ⟨x,hx,ex⟩ : R ∈ Prod.fst '' K := by rw [k.image]; exact right_mem_Icc.mpr (neg_le_self k.nn)
  apply tendsto_order.mpr
  refine ⟨fun a ha => ?_,fun b hb => Eventually.of_forall fun t => ((abs_le.mp (k.bound t)).2).trans_lt hb⟩
  filter_upwards [eventually_gt_atTop ((supAt K 0-x.2)/(R-a)),eventually_gt_atTop 0] with t ht pt
  by_contra! h
  have high := k.le_sup 0 (k.contact t)
  have low := k.le_sup t hx
  rw [ex] at low
  simp only [zero_mul,zero_add] at high
  linarith only [high,low,(div_lt_iff₀ (sub_pos.mpr ha)).mp ht,mul_le_mul_of_nonneg_left h pt.le]

theorem Width.left_limit (k : Width K R) : Tendsto (absc K) atBot (𝓝 (-R)) := by
  obtain ⟨x,hx,ex⟩ : -R ∈ Prod.fst '' K := by rw [k.image]; exact left_mem_Icc.mpr (neg_le_self k.nn)
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun t => ha.trans_le (abs_le.mp (k.bound t)).1,fun b hb => ?_⟩
  filter_upwards [eventually_lt_atBot ((x.2-supAt K 0)/(b- -R)),eventually_lt_atBot 0] with t ht pt
  by_contra! h
  have high := k.le_sup 0 (k.contact t)
  have low := k.le_sup t hx
  rw [ex] at low
  simp only [zero_mul,zero_add] at high
  linarith only [high,low,(lt_div_iff₀ (sub_pos.mpr hb)).mp ht,mul_le_mul_of_nonpos_left h pt.le]

end Matheron.Profile
