import FourSums
import AreaGrid
import SectionVolume

/-! Equality for two Minkowski increments. If both additions increase
area, equality forces a sum of two transverse one-dimensional sets.
The equality case uses Brunn–Minkowski only for equal areas. -/
open Set MeasureTheory Module ConvexBody
open scoped Pointwise
noncomputable section
namespace Matheron.Mean

private theorem equal_mixed (D H : Figure) (pos : 0 < area H)
    (same : area D = area H) (eq : mixed H D = area H) :
    ∃ z : Plane, (H : Set Plane) = {z} + (D : Set Plane) := by
  have vol {K T : Figure} (e : area K = area T) :
      volume (K : Set Plane) = volume (T : Set Plane) :=
    (ENNReal.toReal_eq_toReal_iff' K.isCompact.measure_lt_top.ne
      T.isCompact.measure_lt_top.ne).mp e
  have edge := vol same
  have nz : volume (H : Set Plane) ≠ 0 := by
    intro z
    simp [area,measureReal_def,z] at pos
  have mid : area ((1-(1/2:ℝ)) • D + (1/2:ℝ) • H) = area H := by
    rw [area_dilates D H (by norm_num) (by norm_num),swap D H,eq,same]
    ring
  have bound := vol mid
  rw [coe_add,coe_smul,coe_smul] at bound
  obtain ⟨z,hz⟩ := D.convex.exists_eq_vadd_of_volume_le D.isCompact (by rwa [edge])
    H.convex H.isCompact nz (by norm_num : (0:ℝ) < 1/2) (by norm_num) (by
      rw [edge,← ENNReal.rpow_add _ _ nz H.isCompact.measure_lt_top.ne,
        sub_add_cancel,ENNReal.rpow_one]
      exact bound.le)
  exact ⟨z,by rw [singleton_add]; exact hz⟩

/-- Both increments may be singular, and no regularity of H is assumed. -/
theorem sum_of_area_equality (H U V : Figure)
    (hu : area H < area (H+U)) (hv : area H < area (H+V))
    (eq : area (H+U+V) * area H = area (H+U) * area (H+V)) :
    0 < area H ∧ area U = 0 ∧ area V = 0 ∧ 0 < area (U+V) ∧
      ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ ∃ z : Plane,
        (H : Set Plane) = {z} + (s • (U : Set Plane) + t • (V : Set Plane)) := by
  have hn : 0 ≤ area H := measureReal_nonneg
  have pos : 0 < area H := by
    apply lt_of_le_of_ne hn
    intro h
    have p := mul_pos (hn.trans_lt hu) (hn.trans_lt hv)
    rw [← eq,← h,mul_zero] at p
    exact lt_irrefl _ p
  have zu : area U = 0 := le_antisymm (le_of_not_gt fun h =>
    (strict_area_cross_of_gain H U V h hv).ne eq) measureReal_nonneg
  have zv : area V = 0 := le_antisymm (le_of_not_gt fun h =>
    (strict_area_cross_of_gain H V U h hu).ne
      (by rw [add_right_comm H V U,mul_comm (area (H+V))]; exact eq)) measureReal_nonneg
  rw [area_sum,zu] at hu
  rw [area_sum,zv] at hv
  have a : 0 < mixed H U := by linarith only [hu]
  have b : 0 < mixed H V := by linarith only [hv]
  rw [area_sum (H+U),add_left,area_sum H U,area_sum H V,zu,zv] at eq
  have rel : area H * mixed U V = 2 * mixed H U * mixed H V := by
    linarith only [eq]
  have gain : 0 < area (U+V) := by
    have w : 0 < mixed U V := pos_of_mul_pos_right
      (rel.symm ▸ mul_pos (mul_pos zero_lt_two a) b) pos.le
    rw [area_sum,zu,zv]
    positivity
  refine ⟨pos,zu,zv,gain,?_⟩
  let s := area H / (2 * mixed H U)
  let t := area H / (2 * mixed H V)
  have ps : 0 < s := div_pos pos (mul_pos zero_lt_two a)
  have pt : 0 < t := div_pos pos (mul_pos zero_lt_two b)
  have us : s * (2 * mixed H U) = area H := div_mul_cancel₀ _ (mul_pos zero_lt_two a).ne'
  have vt : t * (2 * mixed H V) = area H := div_mul_cancel₀ _ (mul_pos zero_lt_two b).ne'
  have scale : area (s • U + t • V) = area H := by
    rw [area_dilates U V ps.le pt.le,zu,zv]
    apply mul_left_cancel₀ pos.ne'
    calc
      _ = 2*s*t*(area H * mixed U V) := by ring
      _ = s*(2*mixed H U)*(t*(2*mixed H V)) := by rw [rel]; ring
      _ = _ := by rw [us,vt]
  have balance : mixed H (s • U + t • V) = area H := by
    rw [add_right,scale_right _ _ ps.le,scale_right _ _ pt.le]
    linarith only [us,vt]
  obtain ⟨z,hz⟩ := equal_mixed _ _ pos scale balance
  rw [coe_add,coe_smul,coe_smul] at hz
  exact ⟨s,t,ps,pt,z,hz⟩

private theorem area_gain (H U : Figure) (pos : 0 < area H)
    (many : (U : Set Plane).Nontrivial) : area H < area (H+U) := by
  by_contra! h
  have hm : 0 ≤ mixed H U := mixedQuermassintegral_nonneg 0 H U
  have hn : 0 ≤ area U := measureReal_nonneg
  have same : area (H+U) = area H := by
    rw [area_sum] at h ⊢
    linarith only [hm,hn,h]
  have eq : mixed (H+U) H = area (H+U) := by
    rw [same,add_left,diag,swap U H]
    rw [area_sum] at h
    linarith only [hm,hn,h]
  obtain ⟨z,hz⟩ := equal_mixed H (H+U) (pos.trans_eq same.symm) same.symm eq
  rw [coe_add,add_comm (H : Set Plane)] at hz
  have sub : (U : Set Plane) ⊆ {z} := Fibre.cancel_subset isCompact_singleton
    (convex_singleton z) H.isCompact H.nonempty hz.le
  exact many.not_subsingleton fun _ hx _ hy => subsingleton_singleton (sub hx) (sub hy)

private theorem flat_rank (U : Figure) (z : area U = 0) :
    finrank ℝ (directions (U : Set Plane)) ≤ 1 := by
  by_contra! large
  have top : directions (U : Set Plane) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have le := Submodule.finrank_le (directions (U : Set Plane))
    rw [finrank_euclideanSpace_fin] at le ⊢
    omega
  have full : (interior (U : Set Plane)).Nonempty := by
    have n := U.nonempty.mono (subset_affineSpan ℝ (U : Set Plane))
    rw [U.convex.interior_nonempty_iff_affineSpan_eq_top,
      ← AffineSubspace.direction_eq_top_iff_of_nonempty n,direction_affineSpan]
    exact top
  exact (Liu.vol_pos ⟨U.convex,U.isCompact,full⟩).ne z.symm

/-- If the lower sum has interior and neither increment is a point,
both increments are one-dimensional with complementary directions.
The lower sum is precisely their translated, separately scaled sum. -/
theorem _root_.Matheron.Boundary.FourSum.increments {C D U V : Figure}
    (fs : Boundary.FourSum (C : Set Plane) (C+U : Figure) D (D+V : Figure))
    (pos : 0 < area (C+D))
    (hu : (U : Set Plane).Nontrivial) (hv : (V : Set Plane).Nontrivial) :
    finrank ℝ (directions (U : Set Plane)) = 1 ∧ finrank ℝ (directions (V : Set Plane)) = 1 ∧
    IsCompl (directions (U : Set Plane)) (directions (V : Set Plane)) ∧
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ ∃ z : Plane,
      (↑(C + D) : Set Plane) = {z} + (s • (U : Set Plane) + t • (V : Set Plane)) := by
  have eq : area (C+D) * area (C+U+(D+V)) = area (C+(D+V)) * area (C+U+D) :=
    fs.volumes
  rw [← add_assoc,← add_assoc,add_right_comm C U D,
    mul_comm (area (C+D)),mul_comm (area (C+D+V))] at eq
  obtain ⟨_,u,v,gain,result⟩ := sum_of_area_equality (C+D) U V
    (area_gain _ _ pos hu) (area_gain _ _ pos hv) eq
  have full : (interior (↑(U+V) : Set Plane)).Nonempty := by
    rw [(U+V).convex.interior_nonempty_iff_affineSpan_eq_top]
    by_contra miss
    have z : volume (↑(U+V) : Set Plane) = 0 := measure_mono_null (subset_affineSpan ℝ _)
      (Measure.addHaar_affineSubspace volume _ miss)
    unfold area at gain
    rw [measureReal_def,z,ENNReal.toReal_zero] at gain
    exact lt_irrefl _ gain
  have span := directions_sup_of_sum ⟨(U+V).convex,(U+V).isCompact,full⟩ (coe_add U V)
  have dim := Submodule.finrank_sup_add_finrank_inf_eq
    (directions (U : Set Plane)) (directions (V : Set Plane))
  rw [span,finrank_top,finrank_euclideanSpace_fin] at dim
  have du := flat_rank U u
  have dv := flat_rank V v
  exact ⟨by omega,by omega,⟨disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (by omega)),
    codisjoint_iff.mpr span⟩,result⟩

end Matheron.Mean
