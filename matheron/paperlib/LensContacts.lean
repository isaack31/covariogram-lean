import LensBasic

open Set Filter MeasureTheory
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

variable {D S : Set Base} {r : Base → ℝ}

private theorem weak_match (h : MomentEven D r 1) (k : IsCompact D) (b : Convex ℝ D)
    (c : ContinuousOn r D) {u w : Base} (hu : u ∈ interior D) (hw : w ∈ interior D) :
    ∃ x ∈ D, ∃ y ∈ D, r x ≤ r y ∧ x-y = u-w := by
  let v := u-w
  have i : u ∈ interior (lens D v) := lens_full hu (by simpa [v] using hw)
  have f := c.mono (show lens D v ⊆ D from inter_subset_left)
  have g : ContinuousOn (fun x => r (x-v)) (lens D v) := on_sub c
  have t := lens_compact k v
  by_contra! no
  have lt (x) (hx : x ∈ lens D v) : r (x-v) < r x := by
    by_contra! le
    exact no x hx.1 (x-v) hx.2 le (sub_sub_cancel x v)
  have e : ∫ x in lens D v, r x - r (x-v) = 0 := by
    rw [integral_sub (f.integrableOn_compact t) (g.integrableOn_compact t),sub_eq_zero]
    simpa only [lens,pow_one] using h.intersection k b c v
  have j := eq_of_nonneg_integral t (lens_convex b v) ⟨_,i⟩ (f.sub g)
    (fun x hx => sub_nonneg.mpr (lt x hx).le) e (interior_subset i)
  exact (sub_pos.mpr (lt u (interior_subset i))).ne' j

/-- At every displacement the two weights agree somewhere, even when
the overlap has zero area. Compactness supplies the limiting contacts. -/
theorem MomentEven.matching (h : MomentEven D r 1) (k : IsCompact D) (b : Convex ℝ D)
    (full : (interior D).Nonempty) (c : ContinuousOn r D)
    {v : Base} (hv : v ∈ D-D) :
    ∃ x ∈ lens D v, r x = r (x-v) := by
  let W := {p : Base × Base | r p.1 - r p.2 ∈ Iic (0:ℝ)}
  let δ (p : Base × Base) := p.1-p.2
  have cd : Continuous δ := continuous_fst.sub continuous_snd
  have cl : IsClosed (δ '' ((D ×ˢ D) ∩ W)) := by
    have a : ContinuousOn (fun p : Base × Base => r p.1) (D ×ˢ D) :=
      c.comp continuous_fst.continuousOn (fun _ hx => hx.1)
    have d : ContinuousOn (fun p : Base × Base => r p.2) (D ×ˢ D) :=
      c.comp continuous_snd.continuousOn (fun _ hx => hx.2)
    exact ((k.prod k).inter_preimage ((a.sub d)) isClosed_Iic |>.image cd).isClosed
  have sub (v : Base) (hv : v ∈ D-D) : ∃ x ∈ lens D v, r x ≤ r (x-v) := by
    have incl : interior D ×ˢ interior D ⊆ δ ⁻¹' (δ '' ((D ×ˢ D) ∩ W)) := by
      rintro ⟨u,w⟩ ⟨hu,hw⟩
      obtain ⟨x,hx,y,hy,le,e⟩ := weak_match h k b c hu hw
      exact ⟨(x,y),⟨⟨hx,hy⟩,sub_nonpos.mpr le⟩,e⟩
    have clo := closure_minimal incl (cl.preimage cd)
    rw [closure_prod_eq,b.closure_interior_eq_closure_of_nonempty_interior full,k.isClosed.closure_eq] at clo
    obtain ⟨u,hu,w,hw,e⟩ := hv
    obtain ⟨⟨x,y⟩,⟨⟨hx,hy⟩,le⟩,j⟩ := clo (show (u,w) ∈ D ×ˢ D from ⟨hu,hw⟩)
    have eq : x-v = y := by rw [← show x-y = v from j.trans e,sub_sub_cancel]
    exact ⟨x,⟨hx,show x-v ∈ D by rwa [eq]⟩,by rw [eq];exact sub_nonpos.mp le⟩
  obtain ⟨x,hx,le⟩ := sub v hv
  obtain ⟨y,hy,ge⟩ := sub (-v) (by obtain ⟨u,hu,w,hw,rfl⟩ := hv; exact ⟨w,hw,u,hu,(neg_sub u w).symm⟩)
  have t : y+v ∈ lens D v := ⟨by simpa using hy.2,by simpa using hy.1⟩
  have f : ContinuousOn (fun z => r z - r (z-v)) (lens D v) :=
    (c.mono inter_subset_left).sub (on_sub c)
  obtain ⟨z,hz,d⟩ := (lens_convex b v).isPreconnected.intermediate_value hx t f
    (show (0:ℝ) ∈ Icc (r x-r (x-v)) (r (y+v)-r (y+v-v)) from
      ⟨sub_nonpos.mpr le,sub_nonneg.mpr (by simpa using ge)⟩)
  exact ⟨z,hz,sub_eq_zero.mp d⟩

end Matheron.Fibre.Modes.Horizontal
