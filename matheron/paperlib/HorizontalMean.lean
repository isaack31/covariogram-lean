import HorizontalReduction
import MeanThick

open Filter Set Metric MeasureTheory Module ConvexBody
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal
open Matheron.Mean

local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {K L P Q : Set E₆} {p q z : E₆ →ₗ[ℝ] Base} {C F : Set Base}
    {r s : Base → ℝ}

/-- A nonzero common-plane direction gives two points of one section
at different vertical coordinates. The scale therefore has positive mass. -/
theorem Sections.positive_mean (H : Sections P p z C r) (n : C.Nonempty)
    (k : IsCompact P) (v : Convex ℝ P) (full : (interior (p '' P)).Nonempty)
    (kp : LinearMap.ker p = directions Q)
    (dim : finrank ℝ (directions P ⊓ directions Q : Submodule ℝ E₆) = 2)
    (iz : Function.Injective (z.comp (directions P ⊓ directions Q : Submodule ℝ E₆).subtype))
    (cr : ContinuousOn r (p '' P)) : 0 < ∫ x in p '' P, r x := by
  let : (volume : Measure Base).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let W := directions P ⊓ directions Q
  let : Nontrivial W := finrank_pos_iff.mp (show 0 < finrank ℝ W by unfold W;rw [dim];decide)
  obtain ⟨w,hw⟩ := exists_ne (0 : W)
  obtain ⟨a,ha,u,hu,t,ht,e⟩ := secant_of_directions v (full.mono interior_subset).of_image w.property.1
  have pz : p (w : E₆) = 0 := LinearMap.mem_ker.mp (kp.symm ▸ w.property.2)
  have ex : p t = p u := by
    have d := congrArg p e
    rw [map_sub,map_smul,pz,smul_zero,sub_eq_zero] at d
    exact d.symm
  have h : p u ∈ p '' P := mem_image_of_mem p hu
  have nz : r (p u) ≠ 0 := by
    intro zero
    obtain ⟨m,hm⟩ := (H _ h).2
    rw [zero,zero_smul_set n,add_zero] at hm
    have same (x) (hx : x ∈ P) (px : p x = p u) : z x = m :=
      mem_singleton_iff.mp (hm ▸ (show z x ∈ planeSection P p z (p u) from ⟨x,⟨hx,px⟩,rfl⟩))
    have d := congrArg z e
    rw [map_sub,map_smul,same u hu rfl,same t ht ex,sub_self] at d
    have wz := (smul_eq_zero.mp d.symm).resolve_left ha.ne'
    exact hw (iz (by rw [map_zero];exact wz))
  have hd := k.image p.continuous_of_finiteDimensional
  have cl : p u ∈ closure (interior (p '' P)) := by
    rw [(v.linear_image p).closure_interior_eq_closure_of_nonempty_interior full]
    exact subset_closure h
  have nn : ∃ x ∈ interior (p '' P), r x ≠ 0 := by
    by_contra! hzero
    apply nz
    exact ((cr _ h).mono interior_subset).eq_const_of_mem_closure (c := 0)
      cl hzero
  obtain ⟨x,hx,hv⟩ := nn
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem hd.measurableSet (fun y hy => (H y hy).1))
    (cr.integrableOn_compact hd)).mpr
  have m := mem_interior_iff_mem_nhds.mp hx
  exact Measure.measure_pos_of_mem_nhds volume (inter_mem ((cr.continuousAt m).eventually_ne hv) m)

/-- A template need not be presented with any choice of centre. -/
structure Model (C : Set Base) : Prop where
  compact : IsCompact C
  convex : Convex ℝ C
  full : (interior C).Nonempty

theorem Sections.hasCentre (H : Sections P p z C r) (c : Model C)
    (e : Base ≃ₗ[ℝ] Plane) {A : Sheets}
    (a : A.panel = (p.prod (e.toLinearMap.comp z)) '' P)
    (even : ∀ F, Mean.defect A.mean F = 0)
    (pos : 0 < ∫ x in p '' P, r x) : HasCentre C := by
  let T : Figure := ⟨e '' C,c.convex.linear_image e.toLinearMap,
    c.compact.image e.toLinearMap.continuous_of_finiteDimensional,
    (c.full.mono interior_subset).image _⟩
  have base : A.D = p '' P := by rw [← A.projection,a,image_image];rfl
  have eq (x) (hx : x ∈ A.D) : ∃ d : Plane, A.g x = d +ᵥ r x • T := by
    obtain ⟨d,h⟩ := (H x (base ▸ hx)).2
    have row : (A.g x : Set Plane) = e '' planeSection P p z x := by
      rw [← A.row hx,a]
      ext w
      constructor
      · rintro ⟨u,hu,hu'⟩
        change (p u,e (z u)) = (x,w) at hu'
        exact ⟨z u,⟨u,⟨hu,(Prod.mk.inj hu').1⟩,rfl⟩,(Prod.mk.inj hu').2⟩
      · rintro ⟨_,⟨u,⟨hu,rfl⟩,rfl⟩,rfl⟩
        exact ⟨u,hu,rfl⟩
    refine ⟨e d,SetLike.coe_injective ?_⟩
    rw [row,h,image_add,image_singleton,image_smul_set,coe_vadd,coe_smul,singleton_add]
    rfl
  have w : HasCentre (T : Set Plane) := by
    apply centred
    intro F
    have i := (A.defect_integral F).2
    have j : (∫ x in A.D, Mean.defect (A.g x) F) = ∫ x in A.D, r x * Mean.defect T F := by
      refine setIntegral_congr_fun A.k.measurableSet ?_
      intro x hx
      obtain ⟨d,h⟩ := eq x hx
      have n := (H x (base ▸ hx)).1
      change Mean.defect (A.g x) F = r x * Mean.defect T F
      rw [h,defect_translate]
      unfold Mean.defect
      rw [Mean.swap (r x • T) F,Mean.swap (r x • T) (-F),
        scale_right _ _ n,scale_right _ _ n,Mean.swap F T,Mean.swap (-F) T,mul_sub]
    rw [j,integral_mul_const,even,mul_zero,base] at i
    exact (mul_eq_zero.mp i).resolve_left pos.ne'
  have cen := centre_of_map (f := e.symm.toLinearMap) w
  change HasCentre (e.symm '' (e '' C)) at cen
  simpa only [image_image,e.symm_apply_apply,image_id'] using cen

end Matheron.Fibre.Modes.Horizontal
