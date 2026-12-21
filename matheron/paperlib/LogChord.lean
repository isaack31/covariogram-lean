import FullChords
import TentAverage
import PhysicalChordBand

/-! No assumption on the distribution of normals is needed in the
logarithmic region. The width in the chosen direction sets the scale. -/
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "E" => EuclideanSpace ℝ (Fin 2)

open Filter

variable {K : Set E} {n : E}

theorem scaled_concave (hK : Body K) (hn : ‖n‖ = 1) :
    ConcaveOn ℝ (Ioo 0 1) (fun u => chordDiameter K n (normalWidth K n * u)) := by
  have p := (middle_chord hK hn).1
  have mem (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      normalWidth K n * x ∈ Icc 0 (normalWidth K n) :=
    ⟨mul_nonneg p.le hx.1.le,mul_le_of_le_one_right p.le hx.2.le⟩
  refine ⟨convex_Ioo _ _,?_⟩
  intro x hx y hy a b ha hb eq
  have e := (full_chord_concave hK hn).2 (mem x hx) (mem y hy) ha hb eq
  simp only [smul_eq_mul] at e ⊢
  rwa [show normalWidth K n*(a*x+b*y) = a*(normalWidth K n*x)+b*(normalWidth K n*y) by ring]

theorem unit_chord (hK : Body K) (hn : ‖n‖ = 1) (w : ℂ) :
    unitTransform (normalWidth K n*w) (fun u => chordDiameter K n (normalWidth K n*u)) =
      (normalWidth K n:ℂ) * (w^2 * chordIntegral K n w) := by
  let W := normalWidth K n
  let f (t : ℝ) := (chordDiameter K n (W*t):ℂ) * decay (W*w) t
  have p : 0 < W := (middle_chord hK hn).1
  have z : (∫ t in Ioc (0:ℝ) 1, f t) = ∫ t in Ioi (0:ℝ), f t := by
    rw [← Ioi_sdiff_Ioi,← integral_indicator (measurableSet_Ioi.diff measurableSet_Ioi),
      ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases h : t ∈ Ioi (1:ℝ)
    · have lt : 1 < t := h
      have gt : W < W*t := by nlinarith
      rw [indicator_of_notMem (show t ∉ Ioi (0:ℝ) \ Ioi 1 from fun hx => hx.2 h),
        indicator_of_mem (show t ∈ Ioi (0:ℝ) from zero_lt_one.trans lt)]
      unfold f
      rw [chord_outside hK gt,Complex.ofReal_zero,zero_mul]
    · have le : t ≤ 1 := le_of_not_gt h
      simp [indicator_apply,le]
  have scale : chordIntegral K n w = (W:ℂ) * ∫ t in Ioi (0:ℝ), f t := by
    simpa only [mul_one,Complex.real_smul,rescaledChord,div_one,f] using
      chordIntegral_scale K n w p zero_lt_one
  change ((W:ℂ)*w)^2 * (∫ t in Ioc (0:ℝ) 1, f t) = (W:ℂ) * (w^2 * chordIntegral K n w)
  rw [z,scale]
  ring

theorem log_chord_bound (hK : Body K) (hn : ‖n‖ = 1) {w : ℂ}
    (hz : LogRegion (normalWidth K n*w)) :
    0 < chordDiameter K n (normalWidth K n/2) ∧
    chordDiameter K n (normalWidth K n/2) ≤
      normalWidth K n ^ 2 * w.re * (w^2 * chordIntegral K n w).re := by
  have h := log_region_bound (scaled_concave hK hn) (fun _ _ => diam_nonneg) hz
  rw [unit_chord hK hn,Complex.re_ofReal_mul,Complex.re_ofReal_mul,← mul_div_assoc,mul_one] at h
  exact ⟨(middle_chord hK hn).2,h.trans_eq (by ring)⟩

theorem log_chord_zero_free (hK : Body K) (hn : ‖n‖ = 1) {w : ℂ}
    (hz : 1 + Real.log (4*(1+normalWidth K n*‖w‖)) ≤ normalWidth K n*w.re)
    (wide : 2 ≤ normalWidth K n*w.re) : chordIntegral K n w ≠ 0 := by
  have reg : LogRegion (normalWidth K n*w) := by
    rw [LogRegion,Complex.re_ofReal_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (middle_chord hK hn).1]
    exact ⟨wide,hz⟩
  obtain ⟨pos,le⟩ := log_chord_bound hK hn reg
  intro h
  rw [h,mul_zero,Complex.zero_re,mul_zero] at le
  exact pos.not_ge le

/-- The comparison uses the mass at the real frequency. It therefore
controls relative errors even when the profile depends on the frequency. -/
theorem log_chord_comparison (hK : Body K) (hn : ‖n‖ = 1) {w : ℂ}
    (hz : LogRegion (normalWidth K n*w)) :
    0 < (chordIntegral K n w.re).re ∧
    3*w.re^2*(chordIntegral K n w.re).re ≤ 4*(w^2*chordIntegral K n w).re := by
  have hr := hz.real
  have cmp := log_region_comparison (scaled_concave hK hn) (fun _ _ => diam_nonneg) hz
  rw [Complex.re_ofReal_mul,Complex.ofReal_mul] at hr cmp
  rw [unit_chord hK hn,unit_chord hK hn,Complex.re_ofReal_mul,Complex.re_ofReal_mul,
    ← Complex.ofReal_pow,Complex.re_ofReal_mul] at cmp
  have pw := (middle_chord hK hn).1
  constructor
  · obtain ⟨mid,top⟩ := log_chord_bound hK hn hr
    rw [Complex.ofReal_re,← Complex.ofReal_pow,Complex.re_ofReal_mul] at top
    have wx : 0 < w.re := pos_of_mul_pos_right
      (by simpa only [Complex.re_ofReal_mul] using hz.pos) pw.le
    exact pos_of_mul_pos_right (pos_of_mul_pos_right (mid.trans_le top) (by positivity))
      (sq_nonneg _)
  · apply le_of_mul_le_mul_left _ pw
    linarith only [cmp]

theorem log_chord_stability (hK : Body K) (hn : ‖n‖ = 1) {w value : ℂ}
    (hz : LogRegion (normalWidth K n*w)) {ε : ℝ}
    (small : 4*‖w‖^2*ε < 3*w.re^2)
    (err : ‖value - chordIntegral K n w‖ ≤ ε*(chordIntegral K n w.re).re) :
    value ≠ 0 := by
  obtain ⟨p,h⟩ := log_chord_comparison hK hn hz
  intro eq
  rw [eq,zero_sub,norm_neg] at err
  have b := (le_abs_self _).trans (Complex.abs_re_le_norm (w^2*chordIntegral K n w))
  rw [norm_mul,norm_pow] at b
  linarith only [h,b,mul_lt_mul_of_pos_right small p,mul_le_mul_of_nonneg_left err (sq_nonneg ‖w‖)]

end Matheron.Contact
