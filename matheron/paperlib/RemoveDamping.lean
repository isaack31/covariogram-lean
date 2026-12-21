import DampedCut

/-! No smallness of the product of the damping and the full height
is needed. Cut first, then choose the extra damping, then the index. -/
open Set MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace Matheron.Contact.Tangential

structure PoleCaps (A : ℕ → SlabChart) (W a : ℕ → ℝ) (q C L : ℝ) : Prop where
  power : q < 1
  size : 0 ≤ C
  tall : Tendsto W atTop atTop
  valid : ∀ᶠ j in atTop, (A j).Valid (W j) q C L ∧ 0 ≤ a j ∧
    ∀ z ∈ (A j).body, 0 ≤ z.1
  front : ∀ T > 0, ∃ M : ℝ, ∀ᶠ j in atTop, volume.real ((A j).frontCap T) ≤ M
  back : ∀ T > 0, Tendsto (fun j =>
    damp (a j) (W j-T) * volume.real ((A j).backCap (W j) T)) atTop (𝓝 0)

namespace PoleCaps

variable {A : ℕ → SlabChart} {W a : ℕ → ℝ} {q C L : ℝ}

private theorem ends (h : PoleCaps A W a q C L) {T ε : ℝ} (p : 0 < T) (pe : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ j in atTop,
      ‖((A j).attenuate (a j+r)).ends (W j) T - ((A j).attenuate (a j)).ends (W j) T‖ < ε := by
  obtain ⟨M,hi⟩ := h.front T p
  have sm : Tendsto (fun r : ℝ => r*T*exp L*M) (𝓝[>] 0) (𝓝 0) := by
    have id0 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
      tendsto_id
    simpa only [zero_mul] using ((id0.mul_const T).mul_const (exp L)).mul_const M
  have low := (h.back T p).const_mul (exp L)
  rw [mul_zero] at low
  filter_upwards [self_mem_nhdsWithin,sm.eventually (gt_mem_nhds (half_pos pe))] with r hr sr
  have pr : 0 ≤ r := (show 0 < r from hr).le
  filter_upwards [h.valid,hi,low.eventually (gt_mem_nhds (half_pos pe))] with j v hj lj
  apply lt_of_le_of_lt (SlabChart.ends_change v.1 v.2.1 pr v.2.2 T)
  have bd := (mul_le_mul_of_nonneg_left hj
    (by positivity : 0 ≤ r*T*exp L)).trans_lt sr
  exact (add_lt_add bd lj).trans_eq (add_halves ε)

private theorem average {x y u v s t : ℂ} {ε : ℝ}
    (a : ‖x-u‖ < ε/2) (b : ‖y-v‖ < ε/2) (c : ‖s‖ < ε/4) (d : ‖t‖ < ε/4) :
    ‖(x+y)/2 + s - ((u+v)/2 + t)‖ < ε := by
  rw [add_sub_add_comm,← sub_div,add_sub_add_comm]
  apply lt_of_le_of_lt (norm_add_le _ _)
  rw [norm_div,Complex.norm_ofNat]
  linarith only [a,b,c,d,norm_add_le (x-u) (y-v),norm_sub_le s t]

/-- Uniform comparison between damped and undamped physical integrals,
with the auxiliary damping chosen before the frequency index. -/
theorem remove (h : PoleCaps A W a q C L) {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ j in atTop,
      ‖((A j).attenuate (a j+r)).total - ((A j).attenuate (a j)).total‖ < ε := by
  have small := (tendsto_rpow_neg_atTop (sub_pos.mpr h.power)).const_mul
    (4 * (edgeCost q * (6*(weightCeiling L*C))))
  rw [mul_zero,neg_sub] at small
  obtain ⟨R,hR,sm⟩ := ((eventually_ge_atTop (2*π)).and
    (small.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)))).exists
  have pr : 0 < R := by linarith [pi_pos]
  filter_upwards [self_mem_nhdsWithin,h.ends pr (half_pos pe),
    h.ends (add_pos pr pi_pos) (half_pos pe)] with r hr f g
  filter_upwards [f,g,h.valid,h.tall.eventually (eventually_ge_atTop (2*R+2*π))]
    with j hj kj v wide
  have bd (b : ℝ) (pb : 0 ≤ b) : ‖((A j).attenuate b).value (W j) R‖ < ε/4 := by
    rw [SlabChart.value_at]
    exact (v.1.damped_bound pb h.size hR wide h.power).trans_lt sm
  rw [((A j).attenuate (a j+r)).cut_average v.1.compact wide,
    ((A j).attenuate (a j)).cut_average v.1.compact wide]
  exact average hj kj (bd _ (add_nonneg v.2.1 (show 0 < r from hr).le)) (bd _ v.2.1)

end PoleCaps
end Matheron.Contact.Tangential
