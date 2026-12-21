import ColumnBridge
import RearChord

/-! The two-sided sublinear growth bound and the decay at the
rear section follow from the same real column identification. -/
open Set MeasureTheory Filter Matheron.Boundary
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
open Tangential
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {D : Set X} {hd : Body D} {n : X} {h l a W : ℕ → ℝ} {M b : ℝ} {m ζ : ℂ}
  {A : ℕ → SlabChart}

/-- In a slab with longitudinal coordinate x, the depth in the
original projection is h*x/b. No volume bound is part of this datum. -/
structure DepthChart (A : ℕ → SlabChart) (W a : ℕ → ℝ) (D : Set X) (n : X)
    (h : ℕ → ℝ) (b : ℝ) : Prop where
  chart : ∀ᶠ j in atTop, IsCompact (A j).body ∧ Convex ℝ (A j).body ∧ 0 ≤ a j ∧
    Prod.fst '' (A j).body = Icc 0 (W j) ∧ h j * W j = b * normalWidth D n

private theorem ColumnTrace.upper (s : ColumnTrace A a D hd n h l b ζ m)
    (k : ∀ᶠ j in atTop, IsCompact (A j).body) (pl : ∀ j, 0 < l j) :
    ∃ B ≥ (0:ℝ), ∀ᶠ j in atTop, ∀ x > (0:ℝ),
      volume.real (section5 (A j).body x) ≤ B * rescaledChord D n (h j) (l j) (b⁻¹*x) := by
  obtain ⟨pb,_,_,J,_,F,d,kJ,proj,pd,_,_,_,_,eq⟩ := s
  obtain ⟨_,L,bd⟩ := fibreVolume_bounds kJ
  rw [proj] at bd
  obtain ⟨y,hy⟩ := hd.full.mono interior_subset
  have pL := (norm_nonneg _).trans (bd y hy)
  refine ⟨d*L,mul_nonneg pd.le pL,?_⟩
  filter_upwards [k,eq] with j kj id x px
  have vol := id (b⁻¹*x) (mul_pos (inv_pos.mpr pb) px)
  rw [mul_inv_cancel_left₀ pb.ne'] at vol
  have vl : volume.real (section5 (A j).body x) =
      d * (F.column D (fibreVolume J) (h j*(b⁻¹*x)) / l j) := by
    rcases vol with v|⟨d1,τ,δ,mem⟩
    · exact v
    rw [d1,one_mul]
    exact F.slice_volume kJ proj (compact_section5 kj _) _ τ δ (pl j) mem
  rw [vl,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ pd.le
  rw [rescaledChord,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((le_abs_self _).trans (F.column_bound hd bd _)) (pl j).le

private theorem refl_chord {w t l : ℝ} (width : t*w = b*normalWidth D n)
    (pb : 0 < b) (x : ℝ) :
    rescaledChord D n t l (b⁻¹*x) = rescaledChord D (-n) t l (b⁻¹*(w-x)) := by
  have eq : t*(b⁻¹*w) = normalWidth D n := by
    rw [mul_left_comm,width,inv_mul_cancel_left₀ pb.ne']
  rw [rescaledChord,rescaledChord,chord_reflect,mul_sub,mul_sub,eq,sub_sub_cancel]

private theorem env_at_depth (pb : 0 < b) {C x : ℝ} (pc : 0 ≤ C) (hx : 1 ≤ x) :
    chordEnvelope C (b⁻¹*x) ≤ C * max 1 ((b⁻¹)^((8:ℝ)/9)) * x^((8:ℝ)/9) := by
  rw [chordEnvelope,Real.mul_rpow (inv_pos.mpr pb).le (zero_le_one.trans hx),mul_assoc]
  refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) pc
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _)
      (Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 8/9))
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (zero_le_one.trans hx) _)

private theorem depth_chord (pb : 0 < b) {R t l w x : ℝ} (hr : 1 ≤ R)
    (cmp : ∀ y > 0, y ≤ normalWidth D n-y → chordDiameter D (-n) y ≤ R * chordDiameter D n y)
    (width : t*w = b*normalWidth D n) (pt : 0 < t) (pl : 0 < l)
    (hx : 1 ≤ Tangential.depth w x) :
    rescaledChord D n t l (b⁻¹*x) ≤ R * rescaledChord D n t l (b⁻¹*Tangential.depth w x) := by
  unfold Tangential.depth at *
  rcases le_total x (w-x) with h|h
  · rw [min_eq_left h]
    exact le_mul_of_one_le_left (div_nonneg Metric.diam_nonneg pl.le) hr
  rw [min_eq_right h] at hx ⊢
  rw [refl_chord width pb,rescaledChord,rescaledChord,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ pl.le
  apply cmp _ (mul_pos pt (mul_pos (inv_pos.mpr pb) (zero_lt_one.trans_le hx)))
  have eq : t*(b⁻¹*w) = normalWidth D n := by
    rw [mul_left_comm,width,inv_mul_cancel_left₀ pb.ne']
  have le := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (inv_pos.mpr pb).le) pt.le
  rw [mul_sub,mul_sub,eq] at le ⊢
  linarith


/-- Once a chart has the correct projected depths, growth at both
ends follows with the same exponent as the planar chord envelope. -/
theorem DepthChart.poles (raw : DepthChart A W a D n h b)
    (s : ColumnTrace A a D hd n h l b ζ m)
    (unit : ‖n‖ = 1) (ph : ∀ᶠ j in atTop, 0 < h j) (pl : ∀ j, 0 < l j)
    (zero : Tendsto h atTop (𝓝 0)) {C R : ℝ} (pc : 0 < C) (hr : 1 ≤ R)
    (cmp : ∀ t > 0, t ≤ normalWidth D n-t → chordDiameter D (-n) t ≤ R * chordDiameter D n t)
    (growth : ∀ᶠ j in atTop, ∀ u > (0:ℝ),
      rescaledChord D n (h j) (l j) u ≤ chordEnvelope C u) :
    ∃ B, PoleSections A W a (8/9) B 1
      (fun j => rescaledChord D (-n) (h j) (l j) b⁻¹) := by
  have pb := s.1
  obtain ⟨L,lp,up⟩ := s.upper (raw.chart.mono fun _ v => v.1) pl
  have tall : Tendsto W atTop atTop := by
    have large : Tendsto (fun j => (h j)⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨zero,ph⟩)
    refine (large.atTop_mul_const (mul_pos pb (middle_chord hd unit).1)).congr' ?_
    filter_upwards [raw.chart,ph] with j v pj
    change (h j)⁻¹ * (b * normalWidth D n) = _
    rw [← v.2.2.2.2,inv_mul_cancel_left₀ pj.ne']
  have pr := zero_lt_one.trans_le hr
  refine ⟨L*R*(C * max 1 ((b⁻¹)^((8:ℝ)/9))),by norm_num,by positivity,tall,?_,L,lp,?_⟩
  · filter_upwards [raw.chart,ph,up,growth,s.2.2.1 1 one_pos] with j v pj ub grow small
    obtain ⟨k,cv,pa,range,width⟩ := v
    refine ⟨⟨k,cv,?_,fun z hz => (small z hz).le,?_⟩,pa,
      fun z hz => range.le (mem_image_of_mem Prod.fst hz)⟩
    · intro x hx
      obtain ⟨⟨t,y⟩,hy,e⟩ := range.ge hx
      exact ⟨y,(show t = x from e) ▸ hy⟩
    intro x hx
    have pd := zero_lt_one.trans_le hx
    have px := pd.trans_le (min_le_left _ _)
    refine (ub x px).trans ?_
    have e := (depth_chord pb hr cmp width pj (pl j) hx).trans
      (mul_le_mul_of_nonneg_left ((grow _ (mul_pos (inv_pos.mpr pb) pd)).trans
        (env_at_depth pb pc.le hx)) pr.le)
    exact (mul_le_mul_of_nonneg_left e lp).trans_eq (by ring)
  filter_upwards [raw.chart,up,tall.eventually (eventually_gt_atTop (1:ℝ))] with j v ub w
  have e := ub (W j-1) (sub_pos.mpr w)
  rw [refl_chord v.2.2.2.2 pb,sub_sub_cancel,mul_one] at e
  exact e.trans (mul_le_mul_of_nonneg_left (le_abs_self _) lp)

end Matheron.Contact
