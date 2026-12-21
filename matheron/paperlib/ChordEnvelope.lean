import ContactScalings
import RearChord

/-! Uniform tangential control in the whole planar projection, including
the supporting faces. The origin of each chord lies on the segment
joining the two poles, in the coordinates of the first chart. -/
open Set Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {D : Set Plane} {n m : Plane} {δ M a : ℝ}
    {A : SideChart D n δ M} {B : SideChart D (-n) δ M}
    {h l : ℕ → ℝ}

private theorem level_abscissa (hd : Body D) (hn : ‖n‖ = 1)
    {c : Plane} (hc : c ∈ D) (mid : A.chart.abscissa c = 0)
    (deep : A.chart.depth c = normalWidth D n) {y : Plane} (hy : y ∈ D) :
    |A.chart.abscissa y| ≤ chordDiameter D n (A.chart.depth y) := by
  have pw := (middle_chord hd hn).1
  have range : A.chart.depth y ∈ Icc 0 (normalWidth D n) := by
    rw [A.depth]
    exact level_range hd hy n
  have top : ((0:ℝ),0) ∈ A.chart.coords '' D := ⟨_,A.pole,A.chart.origin⟩
  have ctr : ((0:ℝ),normalWidth D n) ∈ A.chart.coords '' D :=
    ⟨c,hc,by rw [ArcChart.coords,mid,deep]⟩
  have zero : ((0:ℝ),A.chart.depth y) ∈ A.chart.coords '' D := by
    have mem := A.chart.image_convex hd.convex top ctr
      (sub_nonneg.mpr ((div_le_one pw).mpr range.2)) (div_nonneg range.1 pw.le)
      (sub_add_cancel _ _)
    simpa [smul_eq_mul,div_mul_cancel₀ _ pw.ne'] using mem
  obtain ⟨z,hz,eq⟩ := zero
  obtain ⟨zx,zd⟩ := Prod.mk.inj eq
  have id : chordDiameter D n (A.chart.depth y) = diam (A.chart.chord D (A.chart.depth y)) := by
    simp only [chordDiameter,ArcChart.chord,A.depth]
  have bd := hd.compact.isBounded.subset
    (show A.chart.chord D (A.chart.depth y) ⊆ D from fun _ hx => hx.1)
  have d := dist_le_diam_of_mem bd (show y ∈ A.chart.chord D (A.chart.depth y) from ⟨hy,rfl⟩)
    (show z ∈ A.chart.chord D (A.chart.depth y) from ⟨hz,zd⟩)
  rw [A.chart.dist_on_chord zd.symm,zx,sub_zero] at d
  rw [id]
  exact d

/-- At depth zero, concavity compares the terminal diameter with twice
the diameter at any positive depth in the first half of the body. -/
private theorem diameter_at_end (hd : Body D) (hm : ‖m‖ = 1)
    {H L C R : ℝ} (pH : 0 < H) (pL : 0 < L) (pC : 0 < C) (pR : 0 < R)
    (env : ∀ u > (0:ℝ), rescaledChord D n H L u ≤ chordEnvelope C u)
    (compare : ∀ s > 0, s ≤ normalWidth D m - s →
      chordDiameter D m s ≤ R * chordDiameter D n s)
    {t : ℝ} (ht : 0 ≤ t) (half : t ≤ normalWidth D m - t) :
    chordDiameter D m t / L ≤ 2*(R*C) * max 1 ((t/H)^((8:ℝ)/9)) := by
  have test (s : ℝ) (ps : 0 < s) (hs : s ≤ normalWidth D m - s) :
      chordDiameter D m s / L ≤ R*C * max 1 ((s/H)^((8:ℝ)/9)) := by
    have le := div_le_div_of_nonneg_right (compare s ps hs) pL.le
    rw [mul_div_assoc] at le
    have e := env (s/H) (div_pos ps pH)
    rw [rescaledChord,mul_div_cancel₀ _ pH.ne',chordEnvelope] at e
    rw [mul_assoc]
    exact le.trans (mul_le_mul_of_nonneg_left e pR.le)
  rcases ht.eq_or_lt with z | pt
  · subst t
    let s := min H (normalWidth D m / 2)
    have pw := (middle_chord hd hm).1
    have ps : 0 < s := lt_min pH (half_pos pw)
    have deep : 2*s ≤ normalWidth D m := by
      linarith only [show s ≤ normalWidth D m / 2 from min_le_right _ _]
    have conc := (full_chord_concave hd hm).2
      (show (0:ℝ) ∈ Icc 0 (normalWidth D m) from ⟨le_rfl,pw.le⟩)
      (show 2*s ∈ Icc 0 (normalWidth D m) from ⟨by positivity,deep⟩)
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul,mul_zero,zero_add,show 1/2 * (2*s) = s by ring] at conc
    have edge : chordDiameter D m 0 ≤ 2 * chordDiameter D m s := by
      linarith only [conc,show 0 ≤ chordDiameter D m (2*s) from diam_nonneg]
    have e := test s ps (by linarith only [deep])
    have small : s/H ≤ 1 := (div_le_one pH).mpr (min_le_left _ _)
    rw [max_eq_left (Real.rpow_le_one (div_nonneg ps.le pH.le) small
      (by norm_num : (0:ℝ) ≤ 8/9)),mul_one] at e
    have le := div_le_div_of_nonneg_right edge pL.le
    rw [mul_div_assoc] at le
    refine (le.trans (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 2))).trans ?_
    exact le_mul_of_one_le_right (by positivity) (le_max_left _ _)
  refine (test t pt half).trans ?_
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (mul_nonneg pR.le pC.le) (by norm_num : (1:ℝ) ≤ 2))
    (zero_le_one.trans (le_max_left _ _))

/-- The bound required by the chord field of a physical slab chart.
Both ends use the same height and tangential length, before inclination. -/
theorem ChordBound.two_ends (bound : ChordBound D n h l)
    (hd : Body D) (hn : ‖n‖ = 1) (pd : 0 < δ)
    (shear : A.chart.q = B.chart.q) (flip : B.chart.e 0 = -A.chart.e 0)
    (ra : RegularPole D A.chart.p n) (ratio : SupportRatio D A.chart.p B.chart.p n a)
    (lt : a < 1) (mid : A.chart.abscissa B.chart.p = 0)
    (opp : ∀ y, B.chart.depth y = normalWidth D n - A.chart.depth y)
    (ph : ∀ j, 0 < h j) (pl : ∀ j, 0 < l j) :
    ∃ C > (0:ℝ), ∀ j, ∀ y ∈ D,
      0 ≤ min (A.chart.depth y / h j) (B.chart.depth y / h j) ∧
      |A.chart.abscissa y / l j| ≤ C * max 1
        ((min (A.chart.depth y / h j) (B.chart.depth y / h j))^((8:ℝ)/9)) := by
  obtain ⟨C,pC,env⟩ := bound
  obtain ⟨R,hR,rear⟩ := rear_chord hd hn pd shear flip ra ratio lt
  have pR := zero_lt_one.trans_le hR
  have deep : A.chart.depth B.chart.p = normalWidth D n := by
    have e := opp B.chart.p
    rw [show B.chart.depth B.chart.p = 0 by simp [ArcChart.depth]] at e
    exact (sub_eq_zero.mp e.symm).symm
  have width : normalWidth D (-n) = normalWidth D n := by simp [normalWidth,add_comm]
  refine ⟨2*(R*C),by positivity,fun j y hy => ?_⟩
  have range : A.chart.depth y ∈ Icc 0 (normalWidth D n) := by
    rw [A.depth]
    exact level_range hd hy n
  have back : 0 ≤ B.chart.depth y := by rw [opp]; exact sub_nonneg.mpr range.2
  have le : |A.chart.abscissa y / l j| ≤ chordDiameter D n (A.chart.depth y) / l j := by
    rw [abs_div,abs_of_pos (pl j)]
    exact div_le_div_of_nonneg_right (level_abscissa hd hn B.pole mid deep hy) (pl j).le
  refine ⟨le_min (div_nonneg range.1 (ph j).le) (div_nonneg back (ph j).le),?_⟩
  rcases le_total (A.chart.depth y) (B.chart.depth y) with front | behind
  · rw [min_eq_left (div_le_div_of_nonneg_right front (ph j).le)]
    exact le.trans (diameter_at_end hd hn (ph j) (pl j) pC pR (env j)
      (fun _ _ _ => le_mul_of_one_le_left diam_nonneg hR) range.1
      (by rwa [opp] at front))
  rw [min_eq_right (div_le_div_of_nonneg_right behind (ph j).le)]
  have mirror : chordDiameter D (-n) (B.chart.depth y) = chordDiameter D n (A.chart.depth y) := by
    rw [chord_reflect,opp,sub_sub_cancel]
  rw [← mirror] at le
  refine le.trans (diameter_at_end hd (show ‖-n‖ = 1 by rw [norm_neg,hn])
    (ph j) (pl j) pC pR (env j) ?_ back ?_)
  · intro s ps hs
    rw [width] at hs
    exact rear s ps hs
  rw [width,opp,sub_sub_cancel]
  rwa [opp] at behind

end Matheron.Contact
