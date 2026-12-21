import OnePole
import FullChords

/-! A comparison of the two ends of a chord, uniform up to the
middle of the body. Near zero only the upper support ratio is used. -/
open Set Filter MeasureTheory Metric
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {D : Set X} {n : X} {δ M : ℝ} {A : SideChart D n δ M} {B : SideChart D (-n) δ M}

theorem chord_reflect (D : Set X) (n : X) (t : ℝ) :
    chordDiameter D (-n) t = chordDiameter D n (normalWidth D n-t) := by
  unfold chordDiameter
  congr 1
  ext y
  simp only [mem_ofPred_eq,inner_neg_left,normalWidth]
  exact and_congr_right fun _ => by constructor <;> intro h <;> linarith

theorem rear_chord (hd : Body D) (unit : ‖n‖ = 1) (pδ : 0 < δ)
    (shear : A.chart.q = B.chart.q) (flip : B.chart.e 0 = -A.chart.e 0)
    (ra : RegularPole D A.chart.p n)
    {a : ℝ} (ratio : SupportRatio D A.chart.p B.chart.p n a) (lt : a < 1) :
    ∃ R ≥ (1:ℝ), ∀ t > 0, t ≤ normalWidth D n - t →
      chordDiameter D (-n) t ≤ R * chordDiameter D n t := by
  have small : ∀ᶠ t in 𝓝[>] (0:ℝ), chordDiameter D (-n) t ≤ chordDiameter D n t := by
    filter_upwards [support_chord_upper hd pδ shear flip ra ratio one_pos lt,
      Ioc_mem_nhdsGT pδ] with t pair ht
    simp only [one_mul] at pair
    rw [← (A.ends t ht).2.2.2.2.2,← (B.ends t ht).2.2.2.2.2]
    exact add_le_add pair.1 pair.2
  obtain ⟨a,pa,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp small
  let w := normalWidth D n
  refine ⟨max 1 (w/a),le_max_left _ _,fun t pt half => ?_⟩
  have nn : 0 ≤ chordDiameter D n t := diam_nonneg
  rcases lt_or_ge t a with near|far
  · exact (show chordDiameter D (-n) t ≤ chordDiameter D n t from sub ⟨pt,near⟩).trans
      (le_mul_of_one_le_left nn (le_max_left _ _))
  change t ≤ w-t at half
  have pw := pt.trans_le half
  have h := (full_chord_concave hd unit).2
    (show w-t ∈ Icc 0 w from ⟨pw.le,sub_le_self _ pt.le⟩)
    (show (0:ℝ) ∈ Icc 0 w from ⟨le_rfl,by linarith⟩)
    (div_nonneg pt.le pw.le) (sub_nonneg.mpr ((div_le_one pw).mpr half)) (add_sub_cancel _ _)
  simp only [smul_eq_mul,mul_zero,add_zero,div_mul_cancel₀ _ pw.ne'] at h
  have le := (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ((div_le_one pw).mpr half))
    (show 0 ≤ chordDiameter D n 0 from diam_nonneg))).trans h
  rw [chord_reflect]
  have bd : (w-t)/t ≤ max 1 (w/a) := le_trans
    (div_le_div₀ (by linarith) (sub_le_self _ pt.le) pa far) (le_max_right _ _)
  rw [div_mul_eq_mul_div,div_le_iff₀ pw,mul_comm t,← le_div_iff₀ pt] at le
  exact le.trans (by rw [mul_comm,← div_mul_eq_mul_div]; exact mul_le_mul_of_nonneg_right bd nn)

end Matheron.Contact
