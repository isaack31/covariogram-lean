import CosineBound

/-! A finite dyadic cover for the uniform frequency bounds. The Boolean test
uses only natural numbers. Its soundness does not depend on the depth. -/

namespace Matheron.FourRays

private def halt (L x X y Y : ℕ) : Bool :=
  decide (X^2 + Y^2 < D^2) ||
  (decide (D < y) && decide (4*D^3 < (3*D+x)*(x^2+y^2))) ||
  decide (2*intervalBound x X 314 415 + 2*intervalBound y Y 284 387 +
    intervalBound (x+y) (X+Y) L 332 +
    intervalBound (max (y-X) (x-Y)) (max (Y-x) (X-y)) L 332 < 6*weight)

private def visit (L : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, x, X, y, Y => halt L x X y Y
  | n+1, x, X, y, Y => halt L x X y Y ||
    (let a := (x+X)/2
     let b := (y+Y)/2
     visit L n x a y b && visit L n x a b Y && visit L n a X y b && visit L n a X b Y)

private theorem tall : visit 229 9 0 D 0 (1155*1024) = true := by decide +kernel

/-- The extra cut above the horizontal side of the square. -/
def Inside (u v : ℝ) : Prop :=
  1 ≤ u^2+v^2 ∧ (1 < v → (3+u)*(u^2+v^2) ≤ 4)

def Bands (L : ℕ) (a b d e : ℝ) : Prop :=
  Frequency 314 415 a ∧ Frequency 284 387 b ∧ Frequency L 332 d ∧ Frequency L 332 e

noncomputable def sumCos (u v a b d e : ℝ) : ℝ :=
  2*Real.cos (a*u) + 2*Real.cos (b*v) + Real.cos (d*(u+v)) + Real.cos (e*(u-v))

variable {x X y Y L : ℕ} {u v a b d e : ℝ}

private theorem sub_cast (i j : ℕ) :
    ((i-j : ℕ) : ℝ) = max 0 ((i:ℝ)-j) := by
  rcases le_total j i with h|h
  · rw [Nat.cast_sub h,max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_left (sub_nonpos.mpr (by exact_mod_cast h))]

private theorem diff_range (hu : Within x X u) (hv : Within y Y v) :
    Within (max (y-X) (x-Y)) (max (Y-x) (X-y)) |u-v| := by
  unfold Within
  rw [← abs_of_pos D_pos,← abs_mul,mul_sub,Nat.cast_max,Nat.cast_max]
  simp only [sub_cast]
  refine ⟨max_le (max_le (abs_nonneg _) ?_) (max_le (abs_nonneg _) ?_),abs_le.mpr ⟨?_,?_⟩⟩
  · exact (show (y:ℝ) - X ≤ -(D*u-D*v) by linarith only [hu.2,hv.1]).trans (neg_le_abs _)
  · exact (sub_le_sub hu.1 hv.2).trans (le_abs_self _)
  · rw [neg_le]
    exact (show -(D*u-D*v) ≤ (Y:ℝ) - x by linarith only [hu.1,hv.2]).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  · exact (sub_le_sub hu.2 hv.1).trans ((le_max_right _ _).trans (le_max_right _ _))

private theorem halt_valid (hu : Within x X u) (hv : Within y Y v)
    (dom : Inside u v) (fr : Bands L a b d e) (h : halt L x X y Y = true) :
    sumCos u v a b d e < 0 := by
  simp only [halt,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with (h|⟨hy,h⟩)|h
  · have bad : (X:ℝ)^2 + (Y:ℝ)^2 < (D:ℝ)^2 := by exact_mod_cast h
    have ux := pow_le_pow_left₀ ((Nat.cast_nonneg x).trans hu.1) hu.2 2
    have vy := pow_le_pow_left₀ ((Nat.cast_nonneg y).trans hv.1) hv.2 2
    linarith only [bad,ux,vy,mul_le_mul_of_nonneg_left dom.1 (sq_nonneg (D:ℝ))]
  · have high : 1 < v := by
      apply lt_of_mul_lt_mul_left _ D_pos.le
      rw [mul_one]
      exact lt_of_lt_of_le (by exact_mod_cast hy) hv.1
    have bad : 4*(D:ℝ)^3 < (3*(D:ℝ)+x)*((x:ℝ)^2+(y:ℝ)^2) := by exact_mod_cast h
    have rhs : (3*(D:ℝ)+x)*((x:ℝ)^2+(y:ℝ)^2) ≤ (3*(D:ℝ)+D*u)*((D*u)^2+(D*v)^2) :=
      mul_le_mul (by linarith only [hu.1])
        (add_le_add (pow_le_pow_left₀ (Nat.cast_nonneg _) hu.1 2)
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hv.1 2)) (by positivity)
        (add_nonneg (by positivity) ((Nat.cast_nonneg _).trans hu.1))
    linarith only [bad,rhs,mul_le_mul_of_nonneg_left (dom.2 high) (show (0:ℝ) ≤ (D:ℝ)^3 by positivity)]
  · obtain ⟨fa,fb,fd,fe⟩ := fr
    have hsum : Within (x+y) (X+Y) (u+v) := by
      unfold Within
      rw [mul_add,Nat.cast_add,Nat.cast_add]
      exact ⟨add_le_add hu.1 hv.1,add_le_add hu.2 hv.2⟩
    have ce := interval_bound (diff_range hu hv) fe
    have cos : Real.cos (e*|u-v|) = Real.cos (e*(u-v)) := by
      rcases le_total 0 (u-v) with h'|h'
      · rw [abs_of_nonneg h']
      · rw [abs_of_nonpos h',mul_neg,Real.cos_neg]
    rw [cos] at ce
    have upper : 2*(intervalBound x X 314 415:ℝ) + 2*(intervalBound y Y 284 387:ℝ) +
        intervalBound (x+y) (X+Y) L 332 +
        intervalBound (max (y-X) (x-Y)) (max (Y-x) (X-y)) L 332 < 6*(weight:ℝ) := by
      exact_mod_cast h
    apply lt_of_mul_lt_mul_left _ weight_pos.le
    unfold sumCos
    linarith only [interval_bound hu fa,interval_bound hv fb,interval_bound hsum fd,ce,upper]

private theorem visit_valid (dom : Inside u v) (fr : Bands L a b d e) (n : ℕ)
    (hu : Within x X u) (hv : Within y Y v) (h : visit L n x X y Y = true) :
    sumCos u v a b d e < 0 := by
  induction n generalizing x X y Y with
  | zero => exact halt_valid hu hv dom fr h
  | succ n ih =>
    rw [visit,Bool.or_eq_true] at h
    rcases h with h|h
    · exact halt_valid hu hv dom fr h
    simp only [Bool.and_eq_true] at h
    rcases le_total (D*u) (((x+X)/2:ℕ):ℝ) with left|right <;>
      rcases le_total (D*v) (((y+Y)/2:ℕ):ℝ) with low|high
    · exact ih ⟨hu.1,left⟩ ⟨hv.1,low⟩ h.1.1.1
    · exact ih ⟨hu.1,left⟩ ⟨high,hv.2⟩ h.1.1.2
    · exact ih ⟨right,hu.2⟩ ⟨hv.1,low⟩ h.1.2
    · exact ih ⟨right,hu.2⟩ ⟨high,hv.2⟩ h.2

theorem quadrant (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (dom : Inside u v)
    (h : v ≤ 1.155) (f : Bands 229 a b d e) :
    sumCos u v a b d e < 0 := by
  have wu : Within 0 D u := by
    unfold Within
    rw [Nat.cast_zero]
    exact ⟨mul_nonneg D_pos.le hu,mul_le_of_le_one_right D_pos.le hu'⟩
  apply visit_valid dom f _ wu _ tall
  norm_num [Within,D]
  constructor <;> linarith

end Matheron.FourRays
