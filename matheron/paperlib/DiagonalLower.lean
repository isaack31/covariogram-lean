import CapIntegral

/-! Two chords of the disk for the positive part, and the square
plus the triangular excess for the negative part of the cosine integral. -/
open Set MeasureTheory Real
noncomputable section
namespace Matheron.FourRays

private theorem disk_chord {s r a b M C : ℝ} (pos : 0 < r)
    (low : a*r ≤ s) (high : s ≤ b*r) (ab : a < b)
    (one : (a*r)^2+(M*a+C)^2 ≤ 2) (two : (b*r)^2+(M*b+C)^2 ≤ 2) :
    s^2+(M/r*s+C)^2 ≤ 2 := by
  let u := s/r
  have au : a ≤ u := (le_div_iff₀ pos).mpr low
  have ub : u ≤ b := (div_le_iff₀ pos).mpr high
  rw [show M/r*s = M*u by unfold u; ring,show s = u*r from (div_mul_cancel₀ _ pos.ne').symm]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ab)
  have convex := mul_nonneg (mul_nonneg (sub_nonneg.mpr au) (sub_nonneg.mpr ub))
    (mul_nonneg (sub_nonneg.mpr ab.le) (add_nonneg (sq_nonneg r) (sq_nonneg M)))
  linarith only [convex,mul_le_mul_of_nonneg_left one (sub_nonneg.mpr ub),
    mul_le_mul_of_nonneg_left two (sub_nonneg.mpr au)]

private theorem central {f : ℝ → ℝ} {r : ℝ}
    (int : Integrable (fun s => cos (2.29*s)*f s))
    (disk : ∀ s w : ℝ, s^2+w^2 ≤ 2 → w ≤ f s) (pos : 0 < r)
    (eq : 2.29*r = π/4) :
    2.29*1.23 + 0.319 ≤ 2.29^2*(∫ s in (0:ℝ)..2*r, cos (2.29*s)*f s) := by
  have upper : r ≤ 0.344 := by linarith only [eq,pi_lt_d4]
  have sq := pow_le_pow_left₀ pos.le upper 2
  have cmp (s : ℝ) (low : 0 ≤ s) (high : s ≤ 2*r) : 0 ≤ cos (2.29*s) :=
    cos_nonneg_of_mem_Icc ⟨by linarith only [low,pi_pos],by linarith only [high,eq]⟩
  have rr : r ≤ 2*r := by linarith only [pos]
  have first := affine_lower (w := f) 2.29 (-0.04/r) 1.41 int.intervalIntegrable pos.le
    (fun s hs => mul_le_mul_of_nonneg_left
      (disk s _ (disk_chord (a := 0) (b := 1) pos (by simpa using hs.1)
        (by simpa using hs.2) (by norm_num) (by norm_num) (by linarith only [sq])))
      (cmp s hs.1 (hs.2.trans rr)))
  have last := affine_lower (w := f) 2.29 (-0.14/r) 1.51 int.intervalIntegrable rr
    (fun s hs => mul_le_mul_of_nonneg_left
      (disk s _ (disk_chord (a := 1) (b := 2) pos (by simpa using hs.1)
        hs.2 (by norm_num) (by linarith only [sq]) (by linarith only [sq])))
      (cmp s (pos.le.trans hs.1) hs.2))
  rw [div_mul_cancel₀ _ pos.ne',eq,mul_zero,sin_zero,cos_zero] at first
  rw [show 2.29*(2*r) = π/2 by linarith only [eq],sin_pi_div_two,cos_pi_div_two,
    show -0.14/r*(2*r) = -0.28 by field_simp; ring,
    div_mul_cancel₀ _ pos.ne',eq] at last
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (show IntervalIntegrable (fun s => cos (2.29*s)*f s) volume 0 r from int.intervalIntegrable)
    int.intervalIntegrable]
  have u : 0.7 ≤ cos (π/4) := by
    rw [cos_pi_div_four]
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),sqrt_nonneg (2:ℝ)]
  have v : 2.9 ≤ 1/r := (le_div_iff₀ pos).mpr (by linarith only [upper])
  simp only [div_eq_mul_inv] at first last u v
  linarith only [first,last,v,mul_le_mul u v (by positivity) (by linarith only [u])]

private theorem far {f G : ℝ → ℝ} {q : ℝ}
    (int : Integrable (fun s => cos (2.29*s)*f s))
    (gi : Integrable G) (gn : ∀ s, 0 ≤ G s) (cap : (∫ s, G s) ≤ 0.045)
    (upper : ∀ s ∈ Icc (0:ℝ) 2, f s ≤ 2-s+G s)
    (eq : 2.29*q = π/2) :
    -cos (2.29*2) - 2.29*(2-q) - 2.29^2*0.045 ≤
      2.29^2*(∫ s in q..2, cos (2.29*s)*f s) := by
  have pq : 0 ≤ q := by linarith only [eq,pi_pos]
  have lim : q ≤ 2 := by linarith only [eq,pi_lt_d4]
  have pos : (∫ s in q..2, G s) ≤ 0.045 := by
    rw [intervalIntegral.integral_of_le lim]
    exact (setIntegral_le_integral gi (Filter.Eventually.of_forall gn)).trans cap
  have cmp : (∫ s in q..2, cos (2.29*s)*((-1)*s+2)) ≤
      (∫ s in q..2, cos (2.29*s)*f s) + ∫ s in q..2, G s := by
    have c : Continuous (fun s => cos (2.29*s)*((-1)*s+2)) := by fun_prop
    rw [← intervalIntegral.integral_add
      (show IntervalIntegrable (fun s => cos (2.29*s)*f s) volume q 2 from int.intervalIntegrable)
      gi.intervalIntegrable]
    apply intervalIntegral.integral_mono_on lim (c.intervalIntegrable _ _)
      (int.intervalIntegrable.add gi.intervalIntegrable)
    intro s hs
    have neg := cos_nonpos_of_pi_div_two_le_of_le
      (show π/2 ≤ 2.29*s by linarith only [eq,hs.1]) (by linarith only [hs.2,pi_gt_d2])
    linarith only [mul_le_mul_of_nonpos_left (upper s ⟨pq.trans hs.1,hs.2⟩) neg,
      mul_le_mul_of_nonneg_right (neg_one_le_cos (2.29*s)) (gn s)]
  have a := mul_le_mul_of_nonneg_left cmp (sq_nonneg 2.29)
  rw [affine_cos,eq,sin_pi_div_two,cos_pi_div_two] at a
  linarith only [a,pos]

theorem diagonal_positive {f G : ℝ → ℝ} (int : Integrable (fun s => cos (2.29*s)*f s))
    (disk : ∀ s w : ℝ, s^2+w^2 ≤ 2 → w ≤ f s)
    (gi : Integrable G) (gn : ∀ s, 0 ≤ G s) (cap : (∫ s, G s) ≤ 0.045)
    (upper : ∀ s ∈ Icc (0:ℝ) 2, f s ≤ 2-s+G s) :
    0 < ∫ s in Ioc (0:ℝ) 2, cos (2.29*s)*f s := by
  let r := π/4/2.29
  have eq : 2.29*r = π/4 := by unfold r; ring
  have a := central int disk (by unfold r; positivity) eq
  have b := far int gi gn cap upper (q := 2*r) (by linarith only [eq])
  have c : 0.12 ≤ -cos (2.29*2) := by
    have p : 0 ≤ 2*π-2.29*2-π/2 := by linarith only [pi_gt_d2]
    have u : 2*π-2.29*2-π/2 ≤ 0.14 := by linarith only [pi_lt_d4]
    have z := sin_ge_sub_cube p
    rw [sin_sub_pi_div_two,cos_two_pi_sub] at z
    linarith only [z,pi_gt_d2,pow_le_pow_left₀ p u 3]
  rw [← intervalIntegral.integral_of_le zero_le_two,
    ← intervalIntegral.integral_add_adjacent_intervals
      (show IntervalIntegrable (fun s => cos (2.29*s)*f s) volume 0 (2*r) from int.intervalIntegrable)
      int.intervalIntegrable]
  linarith only [a,b,c,eq,pi_gt_d2]

end Matheron.FourRays
