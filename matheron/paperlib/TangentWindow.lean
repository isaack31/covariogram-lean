import TangentExit

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K L : Set E}
    {A B : C(E, ℝ)} {p q : E → E → ℝ}

namespace Windows

open Caps
open scoped Classical

theorem side (hK : Body K) {p n w : E} (hp : p ∈ K) (hn : ‖n‖ = 1)
    (contact : depth hK n p = 0)
    (unique : ∀ v : E, ‖v‖ = 1 → depth hK v p = 0 → v = n) (hw : ⟪n,w⟫ ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (p + t • w ∈ K ↔ ⟪n,w⟫ < 0) := by
  rcases hw.lt_or_gt with h|h
  · exact (inward hK hp hn unique h).mono (fun _ m => iff_of_true m h)
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  refine iff_of_false (fun m => ?_) (not_lt.mpr h.le)
  have l := depth_nonneg hK n m
  rw [depth, inner_add_right, real_inner_smul_right] at l
  unfold depth at contact
  linarith only [l,contact,mul_pos ht h]

/-- At every regular point this works along any transverse ray normalized
by its normal component, in particular both normal and radial coordinates. -/
theorem window (hK : Body K) {p n b : E} (hp : p ∈ K) (hn : ‖n‖ = 1)
    (contact : depth hK n p = 0)
    (unique : ∀ v : E, ‖v‖ = 1 → depth hK v p = 0 → v = n)
    (hb : ⟪n,b⟫ = 1) (v : E) {s : ℝ} (hs : 0 < s) (ne : s ≠ |⟪n,v⟫|) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Exit.test K (t • v) (p - t • (s • b)) =
      if s < |⟪n,v⟫| then 1 else 0 := by
  let w := -(s • b)
  have e : ⟪n,w⟫ = -s := by rw [show w = -(s • b) from rfl,inner_neg_right,
    real_inner_smul_right,hb,mul_one]
  have la : ⟪n,w-v⟫ = -s - ⟪n,v⟫ := by rw [inner_sub_right,e]
  have ra : ⟪n,w+v⟫ = -s + ⟪n,v⟫ := by rw [inner_add_right,e]
  have l : ⟪n,w-v⟫ ≠ 0 := by
    intro h
    have d : ⟪n,v⟫ = -s := by linarith
    exact ne (by rw [d,abs_neg,abs_of_pos hs])
  have r : ⟪n,w+v⟫ ≠ 0 := by
    intro h
    have d : ⟪n,v⟫ = s := by linarith
    exact ne (by rw [d,abs_of_pos hs])
  filter_upwards [inward hK hp hn unique (show ⟪n,w⟫ < 0 by linarith),
    side hK hp hn contact unique l,side hK hp hn contact unique r] with t m lt rt
  rw [sub_eq_add_neg, ← smul_neg,Exit.test_exit _ _ m,sub_eq_add_neg,
    add_assoc,← smul_neg,← smul_add,← sub_eq_add_neg,add_assoc,← smul_add]
  simp only [lt,rt,la,ra]
  rcases le_total 0 ⟪n,v⟫ with h|h
  · rw [abs_of_nonneg h] at ne ⊢
    rcases ne.lt_or_gt with h'|h' <;> split_ifs <;> norm_num <;> linarith
  · rw [abs_of_nonpos h] at ne ⊢
    rcases ne.lt_or_gt with h'|h' <;> split_ifs <;> norm_num <;> linarith

end Windows

end Matheron
