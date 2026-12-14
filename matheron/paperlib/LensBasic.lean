import HorizontalLens

open Set Filter MeasureTheory
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

variable {D S : Set Base} {r : Base → ℝ}

/-- The first copy is fixed. The second is read at x-v. -/
def lens (D : Set Base) (v : Base) := D ∩ {x | x-v ∈ D}

theorem lens_compact (k : IsCompact D) (v : Base) : IsCompact (lens D v) :=
  k.inter_right (k.isClosed.preimage (continuous_id.sub continuous_const))

theorem lens_convex (b : Convex ℝ D) (v : Base) : Convex ℝ (lens D v) := by
  have e : {x : Base | x-v ∈ D} = (fun x => v+x) '' D := by
    ext x
    exact ⟨fun h => ⟨x-v,h,add_sub_cancel _ _⟩,by rintro ⟨y,hy,rfl⟩;simpa using hy⟩
  unfold lens
  rw [e]
  exact b.inter (b.translate _)

theorem lens_full {x v : Base} (hx : x ∈ interior D) (hy : x-v ∈ interior D) :
    x ∈ interior (lens D v) := by
  rw [lens,interior_inter]
  exact ⟨hx,mem_interior_iff_mem_nhds.mpr
    ((continuousAt_id.sub continuousAt_const).preimage_mem_nhds
      (mem_interior_iff_mem_nhds.mp hy))⟩

theorem on_sub {v : Base} (h : ContinuousOn r D) :
    ContinuousOn (fun x => r (x-v)) (lens D v) :=
  h.comp (continuous_id.sub continuous_const).continuousOn (fun _ hx => hx.2)

theorem extend_eq {u w : Base → ℝ} (b : Convex ℝ D) (full : (interior D).Nonempty)
    (hu : ContinuousOn u D) (hw : ContinuousOn w D) (h : EqOn u w (interior D)) :
    EqOn u w D :=
  h.of_subset_closure hu hw interior_subset
    (by rw [b.closure_interior_eq_closure_of_nonempty_interior full];exact subset_closure)

/-- Pointwise uniqueness on the closed set, including its boundary. -/
theorem eq_of_nonneg_integral (k : IsCompact D) (b : Convex ℝ D)
    (full : (interior D).Nonempty) (c : ContinuousOn r D) (pos : ∀ x ∈ D, 0 ≤ r x)
    (zero : ∫ x in D, r x = 0) : EqOn r (fun _ => 0) D := by
  let : (volume : Measure Base).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  apply extend_eq b full c continuousOn_const
  intro x hx
  by_contra ne
  have m := mem_interior_iff_mem_nhds.mp hx
  have p : 0 < ∫ y in D, r y := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem k.measurableSet pos)
      (c.integrableOn_compact (μ := volume) k)).mpr
    exact Measure.measure_pos_of_mem_nhds volume (inter_mem ((c.continuousAt m).eventually_ne ne) m)
  exact p.ne zero.symm

/-- Two moment identities supply every quadratic, in particular the
squared deficit below an upper bound. -/
theorem TwoEven.squared (h : TwoEven D r) (k : IsCompact D) (b : Convex ℝ D)
    (c : ContinuousOn r D) (M : ℝ) (v : Base) :
    (∫ x in lens D v, (M-r (x-v))^2) = ∫ x in lens D v, (M-r x)^2 := by
  have expand (u : Base → ℝ) (cu : ContinuousOn u (lens D v)) :
      (∫ x in lens D v, (M-u x)^2) =
        (∫ x in lens D v, u x ^ 2) - 2*M*(∫ x in lens D v, u x ^ 1) +
        ∫ _x in lens D v, M^2 := by
    have j := lens_compact k v
    have i (n : ℕ) : IntegrableOn (fun x => u x ^ n) (lens D v) := (cu.pow n).integrableOn_compact j
    have e (x) : (M-u x)^2 = u x^2 - 2*M*(u x ^ 1) + M^2 := by ring
    have diff : IntegrableOn (fun x => u x^2 - 2*M*(u x ^ 1)) (lens D v) :=
      (i 2).sub ((i 1).const_mul (2*M))
    have const : IntegrableOn (fun _ => M^2) (lens D v) := integrableOn_const j.measure_lt_top.ne
    simp_rw [e]
    rw [integral_add diff const,
      integral_sub (i 2) ((i 1).const_mul (2*M)),integral_const_mul]
  rw [expand _ (on_sub c),expand _ (c.mono inter_subset_left)]
  unfold lens
  rw [h.intersection k b c 2 (by simp) v,h.intersection k b c 1 (by simp) v]

end Matheron.Fibre.Modes.Horizontal
