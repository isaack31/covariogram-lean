import PhysicalRow
import InclinedEnvelope

/-! A single untilted chord bound controls the middle slabs and both
finite windows. The box size is fixed before the index is chosen. -/
open Set MeasureTheory Real Filter
noncomputable section
namespace Matheron.Contact.Tangential
local notation "Y" => EuclideanSpace ℝ (Fin 4)

structure ChordChart (A : SlabChart) (W t q C B L : ℝ) : Prop where
  compact : IsCompact A.body
  convex : Convex ℝ A.body
  first : (section5 A.body 0).Nonempty
  last : (section5 A.body W).Nonempty
  bounded : ∀ z ∈ A.body, ‖A.exponent z‖ ≤ L
  chord : ∀ x y, (x,y) ∈ A.body →
    0 ≤ depth W (x+t*y 0) ∧ |y 0| ≤ C * max 1 ((depth W (x+t*y 0))^q)
  transverse : ∀ x y, (x,y) ∈ A.body → ∀ i : Fin 4, |y i.succ| ≤ B

variable {q C T B L : ℝ} {pack : ℝ × Y → Five}

theorem fit_chords (hq : q ∈ Ico (0:ℝ) 1) (hc : 0 ≤ C) (ht : 0 ≤ T)
    (coord : ∀ z : ℝ × Y, pack z 0 = z.1) {R a : ℝ} (hr : 1 ≤ R) (ha : 0 < a) :
    ∀ᶠ M : ℝ in atTop, ∀ {A : SlabChart} {W t : ℝ}, |t| ≤ T →
      ChordChart A W t q C B L → A.Fits pack 0 a t (R/a) M ∧ A.Fits pack W (-a) t (R/a) M := by
  obtain ⟨D,hd,bound⟩ := inclined_chord hq hc ht
  filter_upwards [eventually_ge_atTop (D*R^q/a),eventually_ge_atTop ((R+T*(D*R^q))/a)]
    with M mu mv
  intro A W t atilt data
  have tight (z : Base) (hz : z ∈ gate t (R/a)) (r : ℝ) (hr0 : 0 ≤ r)
      (le : r ≤ a*z.2) (width : |a*z.1| ≤ C * max 1 (r^q)) : z ∈ box M := by
    have nonneg : 0 ≤ z.2 := nonneg_of_mul_nonneg_right (hr0.trans le) ha
    have up : a*z.2 ≤ R + T*|a*z.1| := by
      have m := mul_le_mul_of_nonneg_left (show z.2 ≤ R/a+t*z.1 from hz) ha.le
      rw [mul_add,mul_div_cancel₀ _ ha.ne',mul_left_comm] at m
      exact m.trans (add_le_add_right ((le_abs_self _).trans
        ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right atilt (abs_nonneg _)))) _)
    have small := bound hr hr0 (le.trans up) width
    have u : |z.1| ≤ M := by
      rw [abs_mul,abs_of_pos ha] at small
      exact ((le_div_iff₀' ha).mpr small).trans mu
    exact ⟨abs_le.mp u,nonneg,((le_div_iff₀' ha).mpr
      (up.trans (add_le_add_right (mul_le_mul_of_nonneg_left small ht) _))).trans mv⟩
  constructor
  · intro z hz y hy
    have h := data.chord _ _ hy
    simp only [coord,zero_add] at h
    rw [show a*(z.2-t*z.1) + t*(a*z.1) = a*z.2 by ring] at h
    exact tight z hz _ h.1 (min_le_left _ _) h.2
  · intro z hz y hy
    have h := data.chord _ _ hy
    simp only [coord] at h
    rw [show W + -a*(z.2-t*z.1) + t*(-a*z.1) = W-a*z.2 by ring,neg_mul,abs_neg] at h
    exact tight z hz _ h.1 ((min_le_right _ _).trans (by rw [sub_sub_cancel])) h.2

end Matheron.Contact.Tangential
