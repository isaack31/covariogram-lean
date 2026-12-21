import ChordMaximum

/-! The two edge integrals of the lengths already handle unequal
horizontal projections. Only equal projections need the midpoint test. -/
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Matheron.Chord
variable {a b d : ℝ} {w v f : ℝ → ℝ}

private theorem of_integrals (cw : Continuous w) (cv : Continuous v) (ha : 0 < a)
    (eq : ∀ t ∈ Icc 0 a, (∫ s in (0:ℝ)..t, w s) = ∫ s in (0:ℝ)..t, v s) :
    EqOn w v (Icc 0 a) := by
  have inside : EqOn w v (Ioo 0 a) := by
    intro t ht
    have same : (fun x => ∫ s in (0:ℝ)..x, w s) =ᶠ[𝓝 t] fun x => ∫ s in (0:ℝ)..x, v s :=
      mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun _ h => eq _ (Ioo_subset_Icc_self h)
    have hw := intervalIntegral.integral_hasDerivAt_right (cw.intervalIntegrable 0 t)
      cw.stronglyMeasurable.stronglyMeasurableAtFilter cw.continuousAt
    have hv := intervalIntegral.integral_hasDerivAt_right (cv.intervalIntegrable 0 t)
      cv.stronglyMeasurable.stronglyMeasurableAtFilter cv.continuousAt
    exact hw.unique (hv.congr_of_eventuallyEq same)
  rw [← closure_Ioo ha.ne]
  exact inside.closure cw cv

private theorem two_plateaus (c : ConcaveOn ℝ (Icc 0 b) w) (ha : 0 < a) (ab : a < b)
    (l : w (b-a) = w 0) (r : w b = w a) : ∀ t ∈ Icc 0 b, w t = w 0 := by
  have minus {u r : ℝ} (pr : 0 < r) (le : u/r ≤ 0) : u ≤ 0 := by
    simpa using (div_le_iff₀ pr).mp le
  have plus {u r : ℝ} (pr : 0 < r) (le : 0 ≤ u/r) : 0 ≤ u := by
    simpa using (le_div_iff₀ pr).mp le
  have zero := left_mem_Icc.mpr (ha.trans ab).le
  have last := right_mem_Icc.mpr (ha.trans ab).le
  have lo : 0 < b-a := sub_pos.mpr ab
  have hi : b-a < b := sub_lt_self _ ha
  have endEq : w b = w 0 := by
    have h := c.slope_anti_adjacent zero last lo hi
    have k := c.slope_anti_adjacent zero last ha ab
    rw [l,sub_self,zero_div] at h
    rw [← r,sub_self,zero_div] at k
    exact le_antisymm (sub_nonpos.mp (minus (sub_pos.mpr hi) h))
      (sub_nonneg.mp (plus (sub_pos.mpr ha) k))
  intro t ht
  rcases ht.1.eq_or_lt with rfl|p
  · rfl
  rcases ht.2.eq_or_lt with rfl|q
  · exact endEq
  have below : w 0 ≤ w t := by
    by_contra! no
    have m := c.slope_anti_adjacent zero last p q
    exact (div_pos (sub_pos.mpr (no.trans_eq endEq.symm)) (sub_pos.mpr q)).not_ge
      (m.trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr no.le) (sub_nonneg.mpr p.le)))
  apply le_antisymm _ below
  rcases lt_trichotomy t (b-a) with lt|eq|gt
  · have h := c.slope_anti_adjacent ht last lt hi
    rw [endEq,l,sub_self,zero_div] at h
    exact sub_nonneg.mp (plus (sub_pos.mpr lt) h)
  · rw [eq,l]
  have h := c.slope_anti_adjacent zero ht lo gt
  rw [l,sub_self,zero_div] at h
  exact sub_nonpos.mp (minus (sub_pos.mpr gt) h)

/-- Profiles on the two ends of the projections, read inwards. -/
def EdgeIntegrals (w v : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ x ∈ Icc 0 (min a b),
    (∫ s in (0:ℝ)..x, w s) = (∫ s in (0:ℝ)..x, v s) ∧
    (∫ s in (0:ℝ)..x, w (a-s)) = ∫ s in (0:ℝ)..x, v (b-s)

private theorem EdgeIntegrals.shorter (h : EdgeIntegrals w v a b)
    (cw : Continuous w) (cv : Continuous v) (ha : 0 < a) (ab : a < b)
    (cc : ConcaveOn ℝ (Icc 0 b) v) :
    ∃ c, (∀ t ∈ Icc 0 a, w t = c) ∧ ∀ t ∈ Icc 0 b, v t = c := by
  unfold EdgeIntegrals at h
  rw [min_eq_left ab.le] at h
  have first := of_integrals cw cv ha (fun _ ht => (h _ ht).1)
  have last : EqOn (fun s => w (a-s)) (fun s => v (b-s)) (Icc 0 a) :=
    of_integrals (by fun_prop) (by fun_prop) ha (fun _ ht => (h _ ht).2)
  have left := last (left_mem_Icc.mpr ha.le)
  have right := last (right_mem_Icc.mpr ha.le)
  simp only [sub_zero,sub_self] at left right
  have flat := two_plateaus cc ha ab (right.symm.trans (first (left_mem_Icc.mpr ha.le)))
    (left.symm.trans (first (right_mem_Icc.mpr ha.le)))
  exact ⟨_,fun t ht => (first ht).trans (flat _ (Icc_subset_Icc_right ab.le ht)),flat⟩

theorem EdgeIntegrals.comparison (h : EdgeIntegrals w v a b)
    (cw : Continuous w) (cv : Continuous v) (cf : Continuous f) (ha : 0 < a) (hb : 0 < b)
    (cc : ConcaveOn ℝ (Icc 0 a) w) (cc' : ConcaveOn ℝ (Icc 0 b) v)
    (nn : ∀ t ∈ Icc 0 a, 0 ≤ w t)
    (mid : a = b → EqOn w v (Icc 0 a) →
      Balance w f a ∧ Balance (fun s => w (a-s)) (fun s => f (a-s)) a) :
    (∃ c, (∀ t ∈ Icc 0 a, w t = c) ∧ ∀ t ∈ Icc 0 b, v t = c) ∨
      (a = b ∧ EqOn w v (Icc 0 a) ∧ ∀ t ∈ Icc 0 a, f t = f 0) := by
  rcases lt_trichotomy a b with lt|rfl|gt
  · exact .inl (h.shorter cw cv ha lt cc')
  · unfold EdgeIntegrals at h
    rw [min_self] at h
    have same := of_integrals cw cv ha fun _ ht => (h _ ht).1
    obtain ⟨front,rear⟩ := mid rfl same
    rcases front.rigidity rear cw cf ha.le cc nn with flat|diff
    · exact .inl ⟨_,flat,fun t ht => (same ht).symm.trans (flat t ht)⟩
    exact .inr ⟨rfl,same,diff⟩
  have flip : EdgeIntegrals v w b a := by
    intro t ht
    rw [min_comm] at ht
    exact ⟨(h _ ht).1.symm,(h _ ht).2.symm⟩
  obtain ⟨c,p,q⟩ := flip.shorter cv cw hb gt cc
  exact .inl ⟨c,q,p⟩

end Matheron.Chord
