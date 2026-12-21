import ClosedPhase
import ProfileGraph

/-! The chord envelope gives the superlinear lower bound directly
on the inverse graph. It does not impose a bounded width. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact
open Real

namespace ChordSides
variable (d : ChordSides) {C q u : ℝ}

theorem graph_growth (pc : 0 < C) (hq : q ∈ Ioo (0:ℝ) 1)
    (env : ∀ s > 0, d.left s + d.right s ≤ C * max 1 (s ^ q)) :
    PowerGrowth d.domain d.graph := by
  have hp : 1 < 1 / q := (one_lt_div hq.1).mpr hq.2
  refine ⟨(C ^ (1 / q))⁻¹,1 / q - 1,1,by positivity,sub_pos.mpr hp,?_⟩
  intro x hx
  let t := d.graph x + 1
  have ht : 1 ≤ t := le_add_of_nonneg_left (d.nonneg _)
  have pt := zero_lt_one.trans_le ht
  have mem : x ∈ d.interval t := by
    rw [← d.cut pt]
    exact ⟨hx,le_add_of_nonneg_right zero_le_one⟩
  have w : |x| ≤ d.left t + d.right t :=
    abs_le.mpr ⟨by linarith [mem.1,d.rn t pt],by linarith [mem.2,d.ln t pt]⟩
  have h := w.trans (env _ pt)
  rw [max_eq_right (one_le_rpow ht hq.1.le)] at h
  have e := rpow_le_rpow (abs_nonneg _) h (zero_le_one.trans hp.le)
  rw [mul_rpow pc.le (by positivity), ← rpow_mul pt.le,
    show q * (1/q) = 1 by rw [one_div,mul_inv_cancel₀ hq.1.ne'],rpow_one] at e
  rw [show (1:ℝ)+(1/q-1) = 1/q by ring,sub_le_iff_le_add,inv_mul_le_iff₀ (by positivity)]
  exact e

theorem closed_graph (r : ℝ) : IsClosed {u | u ∈ d.domain ∧ d.graph u ≤ r} := by
  change IsClosed (phaseCut d.domain d.graph r)
  apply isClosed_iff_frequently.mpr
  intro x hx
  have nr : 0 ≤ r := by
    obtain ⟨y,hy⟩ := hx.exists
    exact (d.nonneg y).trans hy.2
  have aux (ε : ℝ) (pε : 0 < ε) : x ∈ phaseCut d.domain d.graph (r+ε) := by
    have cl : IsClosed (phaseCut d.domain d.graph (r+ε)) := by
      rw [d.cut (add_pos_of_nonneg_of_pos nr pε)]
      exact isClosed_Icc
    exact isClosed_iff_frequently.mp cl x (hx.mono fun _ h =>
      ⟨h.1,h.2.trans (le_add_of_nonneg_right pε.le)⟩)
  exact ⟨(aux 1 one_pos).1,le_of_forall_pos_le_add fun ε he => (aux ε he).2⟩

theorem closedPhase (growth : PowerGrowth d.domain d.graph)
    (hu : u ∈ Ioc (0:ℝ) 1) (bend : u*(d.left 1+d.right 1) < d.left u+d.right u) :
    ClosedPhase d.domain d.graph := by
  refine ⟨?_,d.measurable,d.convex,d.closed_graph,growth⟩
  have pos := (mul_nonneg hu.1.le (add_nonneg (d.ln 1 one_pos) (d.rn 1 one_pos))).trans_lt bend
  have lt : -d.left u < d.right u := by linarith
  exact ⟨_,(d.at_depth hu.1 (left_mem_Icc.mpr lt.le)).1,
    _,(d.at_depth hu.1 (right_mem_Icc.mpr lt.le)).1,lt.ne⟩

end ChordSides

end Matheron.Contact
