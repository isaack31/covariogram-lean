import WallSections
import WallLimit

open Set Metric MeasureTheory Filter ConvexBody
open scoped Pointwise RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron.Wall
open Mean Surface

def proj (e : Four ≃ₗ[ℝ] Product) : Four →ₗ[ℝ] Plane :=
  (LinearMap.fst ℝ Plane Plane).comp e.toLinearMap

def project (e : Four ≃ₗ[ℝ] Product) (C : ConvexBody Four) : ConvexBody Plane where
  carrier := proj e '' (C : Set Four)
  convex' := C.convex.linear_image (proj e)
  isCompact' := C.isCompact.image (proj e).continuous_of_finiteDimensional
  nonempty' := C.nonempty.image _

theorem proj_base (e : Four ≃ₗ[ℝ] Product) (H : Set Four) :
    proj e '' H = base (e '' H) := by rw [base,image_image];rfl

/-- Fubini with an open window on the base. We apply the compact
slice formula to the whole body and to the complement of the window. -/
theorem window {J : Set Product} (k : IsCompact J) {U : Set Plane} (m : IsOpen U) :
    volume.real J - volume.real (J ∩ Prod.fst ⁻¹' Uᶜ) =
      ∫ x in base J, U.indicator (fun _ => fibre J x) x := by
  let G := J ∩ Prod.fst ⁻¹' Uᶜ
  have g : IsCompact G := k.inter_right (m.isClosed_compl.preimage continuous_fst)
  rw [(slices k).2,(slices g).2,← integral_sub (slices k).1 (slices g).1,
    ← integral_indicator (base_compact k).measurableSet]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ base J
  · rw [indicator_of_mem hx]
    by_cases h : x ∈ U
    · have a : slice G x = ∅ := eq_empty_of_forall_notMem fun _ hw => hw.2 h
      rw [indicator_of_mem h,a,measureReal_empty,sub_zero];rfl
    · have a : slice G x = slice J x := Set.ext fun _ => ⟨fun hw => hw.1,fun hw => ⟨hw,h⟩⟩
      rw [indicator_of_notMem h,a,sub_self]
  · have a : slice J x = ∅ := not_nonempty_iff_eq_empty.mp (mt mem_base.mpr hx)
    have b : slice G x = ∅ := eq_empty_of_forall_notMem fun w hw => hx ⟨(x,w),hw.1,rfl⟩
    rw [indicator_of_notMem hx,a,b,sub_self]

theorem change_window {H : Set Four} (k : IsCompact H) (e : Four ≃ₗ[ℝ] Product)
    {d : ℝ} (jac : ∀ {A : Set Four}, IsCompact A → volume.real A = d * volume.real (e '' A))
    {U : Set Plane} (m : IsOpen U) :
    (∫ x in H, U.indicator (fun _ => (1:ℝ)) (proj e x)) =
      d * ∫ x in base (e '' H), U.indicator (fun _ => fibre (e '' H) x) x := by
  let L := (proj e) ⁻¹' U
  have l : IsOpen L := m.preimage (proj e).continuous_of_finiteDimensional
  have g := k.inter_right l.isClosed_compl
  have a : e '' (H ∩ Lᶜ) = (e '' H) ∩ Prod.fst ⁻¹' Uᶜ := by
    ext y
    constructor
    · rintro ⟨x,⟨hx,h⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,h⟩
    · rintro ⟨⟨x,hx,rfl⟩,h⟩
      exact ⟨x,⟨hx,h⟩,rfl⟩
  have j := integral_add_compl l.measurableSet
    (integrableOn_const (μ := volume) (C := (1:ℝ)) k.measure_lt_top.ne)
  change (∫ x in H, L.indicator (fun _ => (1:ℝ)) x) = _
  rw [← window (k.image (show Continuous e from e.toLinearMap.continuous_of_finiteDimensional)) m, mul_sub,
    ← a,← jac k,← jac g,setIntegral_indicator l.measurableSet]
  rw [Measure.restrict_restrict l.measurableSet,Measure.restrict_restrict l.measurableSet.compl,
    inter_comm L,inter_comm Lᶜ] at j
  simp only [setIntegral_const,smul_eq_mul,mul_one] at j ⊢
  exact eq_sub_of_add_eq j

/-- The area identity in weak form. The chart may be oblique.
The same Jacobian that converts ambient volumes converts the two fluxes. -/
theorem projection {H : Set Four} {h : Body H} (B : BoundaryFrame h)
    (e : Four ≃ₗ[ℝ] Product) {q : Body (base (e '' H))} (D : BoundaryFrame q)
    {d : ℝ} (jac : ∀ {A : Set Four}, IsCompact A → volume.real A = d * volume.real (e '' A))
    (C : ConvexBody Four) (origin : 0 ∈ C) :
    (∫ u, cutoff (proj e) C (B.dir u) ∂B.law) =
      d * ∫ v, fibre (e '' H) (D.point v) * (project e C).innerSupportFun (D.dir v) ∂D.law := by
  have k : IsCompact (e '' H) := h.compact.image e.toLinearMap.continuous_of_finiteDimensional
  obtain ⟨A,b⟩ := fibre_bounded k
  have a : Trace D (fibre (e '' H)) := ⟨fibre_meas k,⟨A,fun x _ => b x⟩,
    fibre_limit k (h.convex.linear_image e.toLinearMap) D⟩
  have o : 0 ∈ project e C := ⟨0,origin,map_zero _⟩
  have x := strip_limit B (proj e) C (by decide) origin (trace_one B)
  have y := (strip_limit D (LinearMap.id : Plane →ₗ[ℝ] Plane) (project e C)
    (by decide) o a).const_mul d
  have idwall (u : Plane) : cutoff (LinearMap.id : Plane →ₗ[ℝ] Plane) (project e C) u =
      (project e C).innerSupportFun u := by
    apply indicator_of_mem
    intro w hw
    rw [show w = 0 from hw,inner_zero_left]
  simp only [LinearMap.id_coe,image_id,idwall] at y
  simp only [one_mul,proj_base e H] at x
  refine tendsto_nhds_unique x (y.congr' (.of_forall fun t => ?_))
  rw [← mul_div_assoc]
  exact congrArg (· / t) (change_window h.compact e jac
    (open_exits (base_compact k).isClosed (proj e '' (C : Set Four)) t)).symm

end Matheron.Wall
