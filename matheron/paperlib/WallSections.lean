import MeanLaw
import PlaneDepth

open Set Metric MeasureTheory Filter Module
open scoped Pointwise RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron.Wall
open Mean Surface
abbrev Four := EuclideanSpace ℝ (Fin 4)
abbrev Product := Plane × Plane

def base (J : Set Product) := Prod.fst '' J
def fibre (J : Set Product) (x : Plane) := volume.real (slice J x)

variable {J : Set Product}

theorem mem_base {x : Plane} : x ∈ base J ↔ (slice J x).Nonempty := by
  constructor
  · rintro ⟨⟨a,b⟩,h,rfl⟩
    exact ⟨b,h⟩
  · rintro ⟨b,h⟩
    exact ⟨(x,b),h,rfl⟩

theorem base_compact (k : IsCompact J) : IsCompact (base J) := k.image continuous_fst

theorem base_convex (v : Convex ℝ J) : Convex ℝ (base J) :=
  v.linear_image (LinearMap.fst ℝ Plane Plane)

theorem slice_closed (k : IsCompact J) (x : Plane) : IsCompact (slice J x) :=
  (k.image continuous_snd).of_isClosed_subset
    (k.isClosed.preimage (continuous_const.prodMk continuous_id)) fun w hw => ⟨(x,w),hw,rfl⟩

theorem fibre_bounded (k : IsCompact J) : ∃ A : ℝ, ∀ x, ‖fibre J x‖ ≤ A := by
  refine ⟨volume.real (Prod.snd '' J),fun x => ?_⟩
  rw [fibre,Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_mono (fun w h => ⟨(x,w),h,rfl⟩) (k.image continuous_snd).measure_lt_top.ne

/-- Only compactness is needed, even for empty sections. -/
theorem fibre_closed (k : IsCompact J) (c : ℝ) : IsClosed {x | c ≤ fibre J x} := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  have low : fibre J x < c := lt_of_not_ge hx
  have small : volume (slice J x) < ENNReal.ofReal c := by
    have j := ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt measureReal_nonneg low) |>.mpr low
    rwa [fibre,measureReal_def,ENNReal.ofReal_toReal (slice_closed k x).measure_lt_top.ne] at j
  obtain ⟨U,sub,op,lt⟩ := Set.exists_isOpen_lt_of_lt _ _ small
  let F := J ∩ Prod.snd ⁻¹' Uᶜ
  have l : IsCompact F := k.inter_right (op.isClosed_compl.preimage continuous_snd)
  have no : x ∉ Prod.fst '' F := by
    rintro ⟨⟨a,w⟩,⟨h,b⟩,rfl⟩
    exact b (sub h)
  filter_upwards [(l.image continuous_fst).isClosed.isOpen_compl.mem_nhds no] with y hy
  have incl : slice J y ⊆ U := by
    intro w hw
    by_contra b
    exact hy ⟨(y,w),⟨hw,b⟩,rfl⟩
  exact not_le.mpr (ENNReal.toReal_lt_of_lt_ofReal ((measure_mono incl).trans_lt lt))

theorem fibre_meas (k : IsCompact J) : Measurable (fibre J) :=
  measurable_of_Ici fun c => (fibre_closed k c).measurableSet

theorem fibre_root (k : IsCompact J) (v : Convex ℝ J) :
    ConcaveOn ℝ (base J) (fun x => Real.sqrt (fibre J x)) := by
  refine ⟨base_convex v,?_⟩
  intro x hx y hy a b ha hb hab
  have sub : a • slice J x + b • slice J y ⊆ slice J (a • x + b • y) := by
    rintro _ ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,rfl⟩
    exact v (show (x,p) ∈ J from hp) (show (y,q) ∈ J from hq) ha hb hab
  have fin := ((slice_closed k (a • x + b • y)).measure_lt_top (μ := volume)).ne
  have bm := TauCeti.mul_volume_real_rpow_add_mul_volume_real_rpow_le
    (by simp [Plane] : Module.finrank ℝ Plane ≠ 0)
    (mem_base.mp hx) (mem_base.mp hy) (slice_closed k y).measurableSet.nullMeasurableSet
    ha hb (ne_top_of_le_ne_top fin (measure_mono sub))
  simp only [Plane,finrank_euclideanSpace_fin,Nat.cast_ofNat,← one_div,← Real.sqrt_eq_rpow] at bm
  exact bm.trans (Real.sqrt_le_sqrt (ENNReal.toReal_mono fin (measure_mono sub)))

/-- The area has its actual boundary value as a radial trace. -/
theorem fibre_limit (k : IsCompact J) (v : Convex ℝ J) {h : Body (base J)}
    (B : BoundaryFrame h) (z : sphere (0 : Plane) 1 × ℝ) (hz : 0 < z.2) :
    Tendsto (fun t => fibre J (B.depthPoint t z)) (𝓝[>] 0) (𝓝 (fibre J (B.point z.1))) := by
  have c : Continuous (fun t : ℝ => B.depthPoint t z) := by unfold BoundaryFrame.depthPoint;fun_prop
  have p : Tendsto (fun t => B.depthPoint t z) (𝓝[>] 0) (𝓝 (B.point z.1)) := by
    simpa only [BoundaryFrame.depthPoint,zero_smul,sub_zero] using
      (c.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  let r := fun t : ℝ => 1-t*z.2/B.height z.1
  have dr : Tendsto r (𝓝[>] 0) (𝓝 1) := by
    simpa [r] using ((show Continuous r by unfold r;fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0)).tendsto
  have low : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (r t * Real.sqrt (fibre J (B.point z.1)))^2 ≤ fibre J (B.depthPoint t z) := by
    filter_upwards [self_mem_nhdsWithin,dr.eventually (lt_mem_nhds zero_lt_one)] with t ht hr
    have a : 0 ≤ 1 - r t := by
      unfold r
      rw [sub_sub_cancel]
      exact div_nonneg (mul_nonneg (le_of_lt ht) hz.le) (B.height_pos _).le
    have e := (fibre_root k v).2 (interior_subset B.centre_interior) (B.inside z.1)
      a hr.le (sub_add_cancel _ _)
    have j := B.ray_form t⁻¹ z
    rw [inv_inv,BoundaryFrame.fraction,inv_inv] at j
    rw [j]
    have l := (le_add_of_nonneg_left (mul_nonneg a (Real.sqrt_nonneg _))).trans e
    exact (pow_le_pow_left₀ (mul_nonneg hr.le (Real.sqrt_nonneg _)) l 2).trans_eq
      (Real.sq_sqrt measureReal_nonneg)
  refine tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => ?_⟩
  · have t := (dr.mul (tendsto_const_nhds (x := Real.sqrt (fibre J (B.point z.1))))).pow 2
    rw [one_mul,Real.sq_sqrt (show 0 ≤ fibre J _ from measureReal_nonneg)] at t
    filter_upwards [low,t.eventually (lt_mem_nhds hb)] with _ m l using l.trans_le m
  · filter_upwards [p.eventually ((fibre_closed k b).isOpen_compl.mem_nhds (not_le.mpr hb))]
      with t ht using lt_of_not_ge ht

end Matheron.Wall
