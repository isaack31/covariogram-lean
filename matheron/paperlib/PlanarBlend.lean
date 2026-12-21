import ScaleGap
import ShellTest

/-! Positive area gain from a single nontrivial contact in a plane. -/
open Set MeasureTheory Module
open scoped Pointwise
noncomputable section
namespace Matheron.Mean

open ConvexBody

private theorem blend_area (A B : Figure) {t : ℝ} (ht : 0 ≤ t) :
    area (A + t • B) = (1-t)*area A + t^2 * area B + t*(area (A+B)-area B) := by
  have sc (U V : Figure) {r : ℝ} (p : 0 ≤ r) : mixed (r • U) V = r * mixed U V := by
    rw [swap,scale_right _ _ p,swap V U]
  have ar (U : Figure) {r : ℝ} (p : 0 ≤ r) : area (r • U) = r^2 * area U := by
    rw [← diag,sc _ _ p,scale_right _ _ p,diag]
    ring
  rw [area_sum,ar _ ht,scale_right _ _ ht,area_sum]
  ring

theorem plane_blend_area {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] {U T : Set W}
    (d : finrank ℝ W = 2) (k : IsCompact U) (v : Convex ℝ U) (n : U.Nonempty)
    (kt : IsCompact T) (vt : Convex ℝ T) (nt : T.Nonempty)
    {t : ℝ} (ht : 0 ≤ t) :
    volume.real (T + t • U) =
      (1-t)*volume.real T + t^2 * volume.real U + t*(volume.real (T+U)-volume.real U) := by
  let e : W ≃ₗᵢ[ℝ] Plane := ((stdOrthonormalBasis ℝ W).reindex (finCongr d)).repr
  let A : Figure := ⟨e '' T,vt.linear_image e.toLinearEquiv.toLinearMap,kt.image e.continuous,nt.image e⟩
  let B : Figure := ⟨e '' U,v.linear_image e.toLinearEquiv.toLinearMap,k.image e.continuous,n.image e⟩
  have vol {S : Set W} (hs : IsCompact S) : volume.real (e '' S) = volume.real S := by
    rw [measureReal_def,e.image_eq_preimage_symm,
      e.symm.measurePreserving.measure_preimage hs.measurableSet.nullMeasurableSet]
    rfl
  have sum : area (A+B) = volume.real (T+U) := by
    rw [area,coe_add,← vol (kt.add k),image_add]
    rfl
  have blend : area (A+t • B) = volume.real (T+t • U) := by
    rw [area,coe_add,coe_smul,← vol (kt.add (k.smul t)),
      image_add,image_smul_set]
    rfl
  rw [← blend,blend_area A B ht,sum,show area A = volume.real T from vol kt,
      show area B = volume.real U from vol k]

end Matheron.Mean

namespace Matheron.Boundary
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] {T U : Set Y}

theorem sum_gain (k : IsCompact U) (v : Convex ℝ U)
    (full : (interior U).Nonempty) (kt : IsCompact T)
    {a b : Y} (ha : a ∈ T) (hb : b ∈ T) (ab : a ≠ b) :
    volume.real U < volume.real (T+U) := by
  have sub (x : Y) (hx : x ∈ T) : shifted U (-x) ⊆ T+U := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨x,hx,z,hz,by simp [add_comm]⟩
  let V := shifted (interior U) (-a) ∩ (shifted U (-b))ᶜ
  have op : IsOpen V := ((Homeomorph.subRight (-a)).isOpenMap _ isOpen_interior).inter
    (shifted_compact k (-b)).isClosed.isOpen_compl
  have ne : V.Nonempty := by
    by_contra hn
    have inc : interior U ⊆ {z : Y | z-(-a) ∈ shifted U (-b)} := by
      intro z hz
      by_contra h
      exact hn ⟨_,⟨z,hz,rfl⟩,h⟩
    have cl := closure_minimal inc ((shifted_compact k (-b)).isClosed.preimage
      (continuous_id.sub continuous_const))
    rw [v.closure_interior_eq_closure_of_nonempty_interior full,k.isClosed.closure_eq] at cl
    apply ab
    apply neg_injective
    apply shift_unique k (full.mono interior_subset)
    rintro _ ⟨z,hz,rfl⟩
    exact cl hz
  have vs : V ⊆ (T+U) \ shifted U (-b) := by
    rintro _ ⟨⟨z,hz,rfl⟩,out⟩
    exact ⟨sub a ha ⟨z,interior_subset hz,rfl⟩,out⟩
  have fin : volume (T+U) < ⊤ := (kt.add k).measure_lt_top
  have h := ENNReal.toReal_pos ((op.measure_pos volume ne).trans_le (measure_mono vs)).ne'
    (measure_lt_top_mono sdiff_subset fin).ne
  change 0 < volume.real ((T+U) \ shifted U (-b)) at h
  rw [measureReal_sdiff (sub b hb) (shifted_compact k _).measurableSet fin.ne,shifted_volume] at h
  exact sub_pos.mp h

end Matheron.Boundary
