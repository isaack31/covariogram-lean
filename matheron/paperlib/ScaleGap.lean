import MixedPlane
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! A pointwise comparison of two normalized thickenings of a section. -/
open Set MeasureTheory Module ConvexBody
open scoped Pointwise ENNReal
noncomputable section
namespace Matheron.Mean

theorem mixed_bounds {U T : Figure} {x : Plane} (h : x +ᵥ T ≤ U) :
    area T ≤ mixed U T ∧ mixed U T ≤ area U := by
  have tr (A : Figure) : mixed (x +ᵥ T) A = mixed T A := by
    simpa only [zero_vadd, mixed] using mixedQuermassintegral_vadd 0 x 0 T A
  have lo : mixed (x +ᵥ T) T ≤ mixed U T := mixedQuermassintegral_mono 0 h le_rfl
  have hi : mixed (x +ᵥ T) U ≤ mixed U U := mixedQuermassintegral_mono 0 h le_rfl
  rw [tr, diag] at lo
  rw [tr, swap T U, diag] at hi
  exact ⟨lo, hi⟩

private theorem scale_area (U T : Figure) {s : ℝ} (pos : 0 < s) (one : s ≤ 1) :
    s^2 * area (U + ((1-s)/s) • T) =
      s^2 * area U + 2*s*(1-s) * mixed U T + (1-s)^2 * area T := by
  have nn := div_nonneg (sub_nonneg.mpr one) pos.le
  rw [area_sum,scale_right _ _ nn,← diag (((1-s)/s) • T),scale_right _ _ nn,
    swap (((1-s)/s) • T) T,scale_right _ _ nn,diag]
  field_simp

/-- Comparison with an explicit positive coefficient, allowing the two
figures to have different centres. -/
theorem scale_gap {U T : Figure} {x : Plane} (h : x +ᵥ T ≤ U) {a b : ℝ}
    (hb : 0 < b) (ab : b < a) (ha : a ≤ 1) :
    (a-b)^2 * (area U - area T) ≤
      a^2 * area (U + ((1-a)/a) • T) - b^2 * area (U + ((1-b)/b) • T) := by
  rw [scale_area U T (hb.trans ab) ha,scale_area U T hb (ab.le.trans ha)]
  obtain ⟨lo,hi⟩ := mixed_bounds h
  have p := mul_nonneg (mul_nonneg (sub_nonneg.mpr ab.le) hb.le) (sub_nonneg.mpr hi)
  have q := mul_nonneg (mul_nonneg (sub_nonneg.mpr ab.le) (sub_nonneg.mpr ha)) (sub_nonneg.mpr lo)
  linarith only [p,q]

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

/-- The area estimate in an arbitrary two-dimensional common subspace.
The isometry avoids a choice of area normalization. -/
theorem plane_scale_gap {U T : Set W} (d : finrank ℝ W = 2)
    (k : IsCompact U) (v : Convex ℝ U) (n : U.Nonempty)
    (kt : IsCompact T) (vt : Convex ℝ T) (nt : T.Nonempty)
    (inside : ∃ x : W, {x} + T ⊆ U) {a b : ℝ} (hb : 0 < b) (ab : b < a) (ha : a ≤ 1) :
    (a-b)^2 * (volume.real U - volume.real T) ≤
      a^2 * volume.real (U + ((1-a)/a) • T) - b^2 * volume.real (U + ((1-b)/b) • T) := by
  let e : W ≃ₗᵢ[ℝ] Plane := ((stdOrthonormalBasis ℝ W).reindex (finCongr d)).repr
  let A : Figure := ⟨e '' U, v.linear_image e.toLinearEquiv.toLinearMap, k.image e.continuous, n.image e⟩
  let B : Figure := ⟨e '' T, vt.linear_image e.toLinearEquiv.toLinearMap, kt.image e.continuous, nt.image e⟩
  obtain ⟨x,hx⟩ := inside
  have incl : e x +ᵥ B ≤ A := by
    change (↑(e x +ᵥ B) : Set Plane) ⊆ e '' U
    have le := image_mono (f := e) hx
    rw [image_add,image_singleton,singleton_add] at le
    rw [coe_vadd]
    exact le
  have vol {S : Set W} (hs : IsCompact S) : volume.real (e '' S) = volume.real S := by
    rw [measureReal_def,e.image_eq_preimage_symm,
      e.symm.measurePreserving.measure_preimage hs.measurableSet.nullMeasurableSet]
    rfl
  have plus (t : ℝ) : area (A + t • B) = volume.real (U + t • T) := by
    rw [area,coe_add,coe_smul,← vol (k.add (kt.smul t)),image_add,image_smul_set]
    rfl
  have cmp := scale_gap incl hb ab ha
  rw [plus,plus,show area A = volume.real U from vol k,show area B = volume.real T from vol kt] at cmp
  exact cmp

theorem scale_translate {T : Set W} (d : finrank ℝ W = 2) (v : Convex ℝ T)
    (x : W) {a : ℝ} (p : 0 < a) (h : a ≤ 1) :
    a^2 * volume.real ({x} + T + ((1-a)/a) • T) = volume.real T := by
  have tr (S : Set W) : volume.real ({x} + S) = volume.real S := by
    rw [show {x} + S = x +ᵥ S by rw [singleton_add]; rfl,measureReal_def,measure_vadd]
    rfl
  rw [add_assoc,tr]
  let S := T + ((1-a)/a) • T
  have eq : a • S = T := by
    have g : a • S = a • T + a • (((1-a)/a) • T) :=
      image_add (a • (LinearMap.id : W →ₗ[ℝ] W))
    rw [g,smul_smul,mul_div_cancel₀ _ p.ne',← v.add_smul p.le (sub_nonneg.mpr h),
      add_sub_cancel,one_smul]
  calc
    _ = volume.real (a • S) := by
      symm
      rw [measureReal_def,Measure.addHaar_smul_of_nonneg volume p.le,d,ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg p.le _)]
      rfl
    _ = _ := congrArg volume.real eq

theorem scale_lower {U T : Set W} (d : finrank ℝ W = 2) (k : IsCompact U)
    (kt : IsCompact T) (v : Convex ℝ T) {x : W} (sub : {x} + T ⊆ U)
    {a : ℝ} (p : 0 < a) (h : a ≤ 1) :
    volume.real T ≤ a^2 * volume.real (U + ((1-a)/a) • T) := by
  refine (scale_translate d v x p h).symm.le.trans ?_
  exact mul_le_mul_of_nonneg_left (measureReal_mono
    (Set.add_subset_add sub (Set.Subset.refl _)) (k.add (kt.smul _)).measure_lt_top.ne) (sq_nonneg _)

end Matheron.Mean
