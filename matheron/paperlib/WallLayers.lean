import WallFormula
import BoundaryLayers

open Set Metric MeasureTheory Filter ConvexBody
open scoped Pointwise RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron.Wall
open Mean Surface
open Boundary

variable {J : Set Product}

/-- Actual superlevel sets, including sections of zero area at s = 0. -/
def layer (J : Set Product) (s : ℝ) := {x | x ∈ base J ∧ s ≤ fibre J x}

theorem layer_compact (k : IsCompact J) (s : ℝ) : IsCompact (layer J s) :=
  (base_compact k).inter_right (fibre_closed k s)

theorem layer_convex (k : IsCompact J) (v : Convex ℝ J) (s : ℝ) : Convex ℝ (layer J s) := by
  have pos (x : Plane) : 0 ≤ fibre J x := measureReal_nonneg
  simpa only [layer,Real.sqrt_le_sqrt_iff (pos _)] using (fibre_root k v).convex_ge (Real.sqrt s)

theorem blend_compact (k : IsCompact J) (t : ℝ) : IsCompact (blend J t) :=
  (k.smul (1-t)).add (k.neg.smul t)

theorem base_blend (J : Set Product) (t : ℝ) : base (blend J t) = blend (base J) t := by
  let p := LinearMap.fst ℝ Plane Plane
  change p '' ((1-t) • J + t • (-J)) = _
  rw [image_add,image_smul_comm _ _ _ (map_smul _ _),image_smul_comm _ _ _ (map_smul _ _),image_neg]
  rfl

theorem layer_blend (k : IsCompact J) {t : ℝ} (ht : 0 < t) (lt : t < 1) (s : ℝ) :
    blend (layer J s) t ⊆ layer (blend J t) s := by
  rintro _ ⟨_,⟨x,⟨hx,lx⟩,rfl⟩,_,⟨z,hz,rfl⟩,rfl⟩
  have h : -z ∈ layer J s := hz
  constructor
  · rw [base_blend]
    exact ⟨_,⟨x,hx,rfl⟩,_,⟨z,h.1,rfl⟩,rfl⟩
  apply (ENNReal.ofReal_le_iff_le_toReal
    (slice_closed (blend_compact k t) ((1-t) • x+t • z)).measure_lt_top.ne).mp
  refine (mix_lower (A := slice J x) (slice_closed k (-z)) (ENNReal.ofReal_le_of_le_toReal lx)
    (ENNReal.ofReal_le_of_le_toReal h.2) ht lt).trans (measure_mono ?_)
  rintro _ ⟨_,⟨u,hu,rfl⟩,_,⟨w,hw,rfl⟩,rfl⟩
  exact ⟨_,⟨(x,u),hu,rfl⟩,_,⟨(z,w),show (z,w) ∈ -J from hw,rfl⟩,rfl⟩

def tailMass (J : Set Product) (c : ℝ) := ∫⁻ s in Ioi c, volume (layer J s)

private theorem full_mass (k : IsCompact J) : volume J = tailMass J 0 := by
  rw [Measure.volume_eq_prod,Measure.prod_apply k.measurableSet]
  have e (x) : volume (Prod.mk x ⁻¹' J) = ENNReal.ofReal (fibre J x) :=
    (ENNReal.ofReal_toReal (slice_closed k x).measure_lt_top.ne).symm
  simp_rw [e]
  rw [lintegral_eq_lintegral_meas_le volume (.of_forall fun x => show 0 ≤ fibre J x from
    measureReal_nonneg) (fibre_meas k).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have eq : {x | s ≤ fibre J x} = layer J s := by
    refine Set.ext fun x => ⟨fun h => ⟨?_,h⟩,fun h => h.2⟩
    by_contra he
    have emp := not_nonempty_iff_eq_empty.mp (mt mem_base.mpr he)
    exact (not_le.mpr (show 0 < s from hs)) (by simpa [fibre,emp] using
      (show s ≤ fibre J x from h))
  rw [eq]

/-- Split the layer integral exactly at any common lower bound. -/
theorem split_mass (k : IsCompact J) {c : ℝ} (hc : 0 ≤ c)
    (lo : ∀ x ∈ base J, c ≤ fibre J x) :
    volume J = ENNReal.ofReal c * volume (base J) + tailMass J c := by
  have eq : (∫⁻ s in Ioc 0 c, volume (layer J s)) = ENNReal.ofReal c * volume (base J) := by
    calc
      _ = ∫⁻ _s in Ioc (0:ℝ) c, volume (base J) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact congrArg volume (Set.ext fun x =>
          ⟨fun h => h.1,fun h => ⟨h,hs.2.trans (lo x h)⟩⟩ : layer J s = base J)
      _ = _ := by rw [setLIntegral_const,Real.volume_Ioc,sub_zero,mul_comm]
  rw [full_mass k,tailMass,← Ioc_union_Ioi_eq_Ioi hc,lintegral_union measurableSet_Ioi
    Ioc_disjoint_Ioi_same,eq]
  rfl

theorem flat_mass (k : IsCompact J) {c : ℝ} (hc : 0 ≤ c)
    (lo : ∀ x ∈ base J, c ≤ fibre J x) :
    volume.real J - c * volume.real (base J) = (tailMass J c).toReal := by
  have e := split_mass k hc lo
  have f := (show volume J < ∞ from k.measure_lt_top).ne
  rw [e,ENNReal.add_ne_top] at f
  rw [measureReal_def,e,ENNReal.toReal_add f.1 f.2,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc,
    measureReal_def,add_sub_cancel_left]

variable {c : ℝ}

theorem variation_eq (k : IsCompact J) (n : J.Nonempty) (hc : 0 ≤ c)
    (lo : ∀ x ∈ base J, c ≤ fibre J x) :
    variation J c 0 = (tailMass J c).toReal := by
  rw [variation,← base_blend,show blend J 0 = J by simp [blend,zero_smul_set n.neg],
    flat_mass k hc lo]

theorem variation_at (k : IsCompact J) (hc : 0 ≤ c) (lo : ∀ x ∈ base J, c ≤ fibre J x)
    {t : ℝ} (ht : 0 < t) (lt : t < 1) :
    variation J c t = (tailMass (blend J t) c).toReal := by
  rw [variation,← base_blend]
  apply flat_mass (blend_compact k t) hc
  intro x hx
  have l : layer J c = base J := Set.ext fun y => ⟨fun h => h.1,fun h => ⟨h,lo _ h⟩⟩
  exact (show x ∈ layer (blend J t) c from layer_blend k ht lt c (by rwa [l,← base_blend])).2

theorem comparison (k : IsCompact J) (n : J.Nonempty) (hc : 0 ≤ c)
    (lo : ∀ x ∈ base J, c ≤ fibre J x) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    (∫⁻ s in Ioi c, volume (blend (layer J s) t) - volume (layer J s)) ≤
      ENNReal.ofReal (variation J c t - variation J c 0) := by
  have anti : Antitone (fun s => volume (layer J s)) := by
    intro a b le
    exact measure_mono fun _ h => ⟨h.1,le.trans h.2⟩
  have first (s) : volume (layer J s) ≤ volume (blend (layer J s) t) :=
    mix_lower (layer_compact k _) le_rfl le_rfl ht.1 ht.2
  have finite {A : Set Product} (ka : IsCompact A) : tailMass A c ≠ ∞ := by
    apply ne_top_of_le_ne_top (show volume A ≠ ∞ from ka.measure_lt_top.ne)
    rw [full_mass ka]
    exact lintegral_mono_set (Ioi_subset_Ioi hc)
  rw [variation_at k hc lo ht.1 ht.2,variation_eq k n hc lo,
    ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (finite (blend_compact k t)),
    ENNReal.ofReal_toReal (finite k)]
  have fi := finite k
  unfold tailMass at fi ⊢
  rw [lintegral_sub anti.measurable fi (.of_forall first)]
  exact tsub_le_tsub (lintegral_mono (fun s => measure_mono (layer_blend k ht.1 ht.2 s))) le_rfl

/-- For an asymmetric planar base, a nonpositive boundary test at
a lower bound forces every fibre area, including every boundary value,
to equal that bound. -/
theorem constant_of_test {H : Set Four} (h : Body H) (e : Four ≃ₗ[ℝ] Product)
    {q : Body (base (e '' H))} (D : BoundaryFrame q) (a : Confined h (proj e))
    (bad : ¬ HasCentre (base (e '' H))) (hc : 0 ≤ c)
    (lo : ∀ x ∈ base (e '' H), c ≤ fibre (e '' H) x)
    (test : boundaryIntegral D c ≤ 0) :
    ∀ x ∈ base (e '' H), fibre (e '' H) x = c := by
  have k : IsCompact (e '' H) := h.compact.image e.toLinearMap.continuous_of_finiteDimensional
  have v : Convex ℝ (e '' H) := h.convex.linear_image e.toLinearMap
  have n := (h.full.mono interior_subset).image e
  have gain := gain_zero_of_variation (layer_compact k) (layer_convex k v)
    (excess_derivative h e D a c) test (comparison k n hc lo)
  refine constant_of_gain_zero (p := (LinearMap.id : Plane →ₗ[ℝ] Plane))
    (by simpa only [LinearMap.id_coe,image_id] using q)
    (by simpa only [LinearMap.id_coe,image_id] using bad) (fibre_root k v) hc lo ?_
  simpa only [Boundary.gain,level,layer,LinearMap.id_coe,image_id] using gain

end Matheron.Wall
