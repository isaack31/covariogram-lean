import TransportCentre
import Mathlib.MeasureTheory.Function.Jacobian

open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Transport

open MeasureTheory Metric

/-- The part of the closed base whose gradient lies in a given window. -/
def patch (D : Set V) (F : V → Form) (W : Set Form) := closure D ∩ F ⁻¹' W

/-- Two distinct weights obtained by testing the second family's normals.
They can depend on the direction, but not on the window. -/
def TwoTests (D : Set V) (r : V → ℝ) (F G : V → Form) : Prop :=
  ∃ a b : ℝ, a ≠ b ∧ ∀ W : Set Form, IsCompact W → ∀ t ∈ ({a,b} : Set ℝ),
    (∫ x in patch D F W, r x + t) = ∫ x in patch D G W, r x + t

variable {D : Set V} {r : V → ℝ} {F G : V → Form}

theorem compact_patch (k : IsCompact (closure D)) (c : ContinuousOn F (closure D))
    {W : Set Form} (w : IsCompact W) : IsCompact (patch D F W) :=
  k.of_isClosed_subset (c.preimage_isClosed_of_isClosed isClosed_closure w.isClosed) inter_subset_left

theorem patch_integral (k : IsCompact (closure D)) (cr : ContinuousOn r (closure D))
    (cf : ContinuousOn F (closure D)) {W : Set Form} (w : IsCompact W) (t : ℝ) :
    (∫ x in patch D F W, r x + t) =
      (∫ x in patch D F W, r x) + volume.real (patch D F W) * t := by
  have comp := compact_patch k cf w
  rw [integral_add ((cr.mono inter_subset_left).integrableOn_compact comp)
    (continuousOn_const.integrableOn_compact comp), setIntegral_const, smul_eq_mul]

theorem TwoTests.separate (tests : TwoTests D r F G) (k : IsCompact (closure D))
    (cr : ContinuousOn r (closure D)) (cf : ContinuousOn F (closure D))
    (cg : ContinuousOn G (closure D)) {W : Set Form} (w : IsCompact W) :
    volume.real (patch D F W) = volume.real (patch D G W) ∧
    (∫ x in patch D F W, r x) = ∫ x in patch D G W, r x := by
  obtain ⟨a,b,ab,h⟩ := tests
  have x := h W w a (by simp)
  have y := h W w b (by simp)
  rw [patch_integral k cr cf w a,patch_integral k cr cg w a] at x
  rw [patch_integral k cr cf w b,patch_integral k cr cg w b] at y
  have m : volume.real (patch D F W) = volume.real (patch D G W) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr ab)
    linarith
  rw [m] at x
  exact ⟨m,add_right_cancel x⟩

theorem positive_volume {K : Set V} (k : IsCompact K) {x : V} (n : K ∈ 𝓝 x) :
    0 < volume.real K :=
  ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds volume n).ne' k.measure_lt_top.ne

/-- Equality of the unweighted distributions also controls the boundary
of the gradient image. -/
theorem match_closed (op : IsOpen D) (k : IsCompact (closure D))
    (cf : ContinuousOn F (closure D)) (cg : ContinuousOn G (closure D))
    (h : ∀ W : Set Form, IsCompact W →
      volume.real (patch D F W) = volume.real (patch D G W)) :
    MapsTo F (closure D) (G '' closure D) := by
  have cl := (k.image_of_continuousOn cg).isClosed
  have sub : D ⊆ closure D ∩ F ⁻¹' (G '' closure D) := by
    intro x hx
    refine ⟨subset_closure hx,?_⟩
    change F x ∈ G '' closure D
    by_contra hn
    obtain ⟨W,w,mem,dis⟩ := exists_compact_subset cl.isOpen_compl hn
    have t : patch D F W ∈ 𝓝 x :=
      inter_mem (mem_of_superset (op.mem_nhds hx) subset_closure)
        ((cf.continuousAt (mem_of_superset (op.mem_nhds hx) subset_closure))
          (mem_interior_iff_mem_nhds.mp mem))
    have z : patch D G W = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun y hy => dis hy.2 ⟨y,hy.1,rfl⟩
    have a := positive_volume (compact_patch k cf w) t
    rw [h W w,z] at a
    simp at a
  exact fun {_} hx => (closure_minimal sub (cf.preimage_isClosed_of_isClosed
    isClosed_closure cl) hx).2

end Matheron.Transport
