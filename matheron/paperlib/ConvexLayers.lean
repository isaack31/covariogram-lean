import ProfileLayers

/-! Convex phase sublevels are intervals. Comparing their two endpoints
at different heights gives the concavity needed by the curvature formula. -/
open Set MeasureTheory Metric Filter
open scoped ENNReal Topology
noncomputable section
namespace Matheron.Contact
variable {J : Set ℝ} {φ : ℝ → ℝ} {b : ℝ}

/-- The domain may omit its endpoints. Only its finite sublevels must be
closed. A single strict two-height inequality is the nonlinearity test. -/
structure BoundedPhase (J : Set ℝ) (φ : ℝ → ℝ) : Prop where
  domain : MeasurableSet J
  bound : Bornology.IsBounded J
  measurable : Measurable φ
  convex : ConvexOn ℝ J φ
  nonneg : ∀ x ∈ J, 0 ≤ φ x
  minimum : ∃ x ∈ J, φ x = 0
  closed : ∀ t > 0, IsClosed (phaseCut J φ t)
  bend : ∃ u ∈ Ioc (0:ℝ) 1, u * phaseLength J φ 1 < phaseLength J φ u

namespace BoundedPhase
variable (h : BoundedPhase J φ)

include h

theorem positive : 0 < volume.real J := by
  obtain ⟨u,hu,e⟩ := h.bend
  exact ((mul_nonneg hu.1.le measureReal_nonneg).trans_lt e).trans_le
    (measureReal_mono (show phaseCut J φ u ⊆ J from fun _ i => i.1) h.bound.measure_lt_top.ne)

private theorem ends (t : ℝ) (ht : 0 < t) :
    ∃ l r, l ∈ phaseCut J φ t ∧ r ∈ phaseCut J φ t ∧
      (∀ x ∈ phaseCut J φ t, l ≤ x ∧ x ≤ r) ∧ phaseLength J φ t = r-l := by
  have k : IsCompact (phaseCut J φ t) :=
    h.bound.isCompact_closure.of_isClosed_subset (h.closed t ht)
      (fun _ i => subset_closure i.1)
  obtain ⟨x,hx,e⟩ := h.minimum
  have ne : (phaseCut J φ t).Nonempty := ⟨x,hx,e.trans_le ht.le⟩
  obtain ⟨l,hl⟩ := k.exists_isLeast ne
  obtain ⟨r,hr⟩ := k.exists_isGreatest ne
  have sub (y) (hy : y ∈ phaseCut J φ t) : l ≤ y ∧ y ≤ r := ⟨hl.2 hy,hr.2 hy⟩
  have eq : phaseCut J φ t = Icc l r :=
    Subset.antisymm (fun y hy => sub y hy) ((h.convex.convex_le t).ordConnected.out hl.1 hr.1)
  refine ⟨l,r,hl.1,hr.1,sub,?_⟩
  rw [phaseLength,eq,Real.volume_real_Icc_of_le (hl.2 hr.1)]

theorem concave : ConcaveOn ℝ (Ioi 0) (phaseLength J φ) := by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy a b ha hb eq
  have hz : a*x+b*y ∈ Ioi (0:ℝ) := convex_Ioi (𝕜 := ℝ) _ hx hy ha hb eq
  obtain ⟨l,r,hl,hr,_,ex⟩ := h.ends x hx
  obtain ⟨s,t,hs,ht,_,ey⟩ := h.ends y hy
  obtain ⟨L,R,_,_,lr,ez⟩ := h.ends (a*x+b*y) hz
  have mix {u v} (hu : u ∈ phaseCut J φ x) (hv : v ∈ phaseCut J φ y) :
      a*u+b*v ∈ phaseCut J φ (a*x+b*y) :=
    ⟨h.convex.1 hu.1 hv.1 ha hb eq,(h.convex.2 hu.1 hv.1 ha hb eq).trans
      (add_le_add (mul_le_mul_of_nonneg_left hu.2 ha) (mul_le_mul_of_nonneg_left hv.2 hb))⟩
  have lo := (lr _ (mix hl hs)).1
  have hi := (lr _ (mix hr ht)).2
  simp only [smul_eq_mul,ex,ey,ez]
  linarith only [lo,hi]

theorem top_nonzero : profileWave J φ 1 0 ≠ 0 := by
  have mono : MonotoneOn (phaseLength J φ) (Ioi 0) := by
    intro x _ y _ le
    exact measureReal_mono (show phaseCut J φ x ⊆ phaseCut J φ y from
      fun _ i => ⟨i.1,i.2.trans le⟩) ((h.bound.subset (show phaseCut J φ y ⊆ J from
        fun _ i => i.1)).measure_lt_top.ne)
  obtain ⟨P,sf,repr⟩ := represent_profile h.concave mono (fun _ _ => measureReal_nonneg)
  obtain ⟨u,hu,lt⟩ := h.bend
  rw [← repr u hu.1,← repr 1 zero_lt_one] at lt
  have lower := P.transform_bound hu.1.le hu.2 (sub_pos.mpr lt) le_rfl le_rfl
    (z := Complex.I) (by simp) (by simp)
  intro e
  rw [phase_abel h.domain h.bound.measure_lt_top.ne h.measurable h.nonneg P repr,e] at lower
  simp at lower
  exact lt.ne' (sub_eq_zero.mp lower)

end BoundedPhase
end Matheron.Contact
