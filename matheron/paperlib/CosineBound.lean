import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! A one-sided cosine bound on a nonnegative interval. Fold first,
then evaluate a single polynomial with integral coefficients. -/
open Set
noncomputable section
namespace Matheron.FourRays

private def term (x : ℝ) (k : ℕ) := (-1:ℝ)^k * x^(2*k) / ((2*k).factorial:ℝ)

private theorem pairs (m : ℕ) {x : ℝ} (hx : 0 < x) :
    (∑ k ∈ Finset.range (2*m), ((k.factorial:ℝ)⁻¹ * (x-0)^k) •
      iteratedDerivWithin k Real.cos (Icc 0 x) 0) = ∑ k ∈ Finset.range m, term x k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih]
    rw [Finset.sum_range_succ (n := m)]
    have hb (j : ℕ) := Real.iteratedDerivWithin_cos_Icc j hx (left_mem_Icc.mpr hx.le)
    have ec : iteratedDeriv (2*m) Real.cos 0 = (-1:ℝ)^m := by
      rw [Real.iteratedDeriv_even_cos]
      simp
    have oc : iteratedDeriv (2*m+1) Real.cos 0 = 0 := by
      rw [Real.iteratedDeriv_odd_cos]
      simp
    rw [hb,hb,ec,oc,smul_zero,add_zero,smul_eq_mul,sub_zero]
    unfold term
    ring

private theorem taylor {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ ∑ k ∈ Finset.range 5, term x k := by
  rcases hx.eq_or_lt with h|hx
  · subst x
    norm_num [Finset.sum_range_succ,term,Nat.factorial]
  obtain ⟨z,_,r⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := Real.cos) (n := 7) hx.ne Real.contDiff_cos.contDiffOn
  rw [uIcc_of_le hx.le] at r
  have e : taylorWithinEval Real.cos 7 (Icc 0 x) 0 x = ∑ k ∈ Finset.range 4, term x k := by
    rw [taylor_within_apply]
    exact pairs 4 hx
  change Real.cos x ≤ ∑ k ∈ Finset.range (4+1), term x k
  rw [Finset.sum_range_succ,← e,add_comm]
  apply sub_le_iff_le_add.mp
  rw [r,sub_zero]
  have b := (abs_le.mp (Real.abs_iteratedDeriv_cos_le_one (7+1) z)).2
  calc
    _ ≤ 1*x^(7+1) / ((7+1:ℕ).factorial:ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right b (by positivity)) (by positivity)
    _ = term x 4 := by norm_num [term]

/-- Two-sided bounds for the cosine at a folded argument. -/
theorem cosine_window (x : ℝ) :
    1-x^2/2+x^4/24-x^6/720 ≤ Real.cos x ∧
    Real.cos x ≤ 1-x^2/2+x^4/24-x^6/720+x^8/40320 := by
  have bound {y : ℝ} (hy : 0 ≤ y) :
      1-y^2/2+y^4/24-y^6/720 ≤ Real.cos y ∧
      Real.cos y ≤ 1-y^2/2+y^4/24-y^6/720+y^8/40320 := by
    refine ⟨?_,?_⟩
    · rcases hy.eq_or_lt with h|h
      · subst y
        norm_num
      obtain ⟨z,_,r⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
        (f := Real.cos) (n := 5) h.ne Real.contDiff_cos.contDiffOn
      rw [uIcc_of_le h.le,sub_zero,taylor_within_apply] at r
      change Real.cos y - (∑ k ∈ Finset.range (2*3), ((k.factorial:ℝ)⁻¹ * (y-0)^k) •
        iteratedDerivWithin k Real.cos (Icc 0 y) 0) = _ at r
      rw [pairs 3 h] at r
      have b := Real.cos_le_one z
      norm_num [Finset.sum_range_succ,term,Nat.factorial] at r
      linarith only [r,mul_le_mul_of_nonneg_right b (show 0 ≤ y^6 by positivity)]
    · have h := taylor hy
      norm_num [Finset.sum_range_succ,term,Nat.factorial] at h
      linarith only [h]
  simpa only [Real.cos_abs,Even.pow_abs (by decide : Even 2),Even.pow_abs (by decide : Even 4),
    Even.pow_abs (by decide : Even 6),Even.pow_abs (by decide : Even 8)] using bound (abs_nonneg x)

/-- The nonnegative part at the right endpoint keeps intervals
reaching a full turn valid, even if they extend beyond it. -/
private theorem fold_angle {z d : ℝ} (hd : 0 ≤ d) (lo : d ≤ z)
    (hi : d ≤ max 0 (2*Real.pi-z)) : Real.cos z ≤ Real.cos d := by
  rcases le_total z Real.pi with h|h
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hd h lo
  rcases le_total z (2*Real.pi) with h'|h'
  · rw [← Real.cos_two_pi_sub z]
    rw [max_eq_right (sub_nonneg.mpr h')] at hi
    exact Real.cos_le_cos_of_nonneg_of_le_pi hd (by linarith) hi
  · rw [max_eq_left (sub_nonpos.mpr h')] at hi
    rw [le_antisymm hi hd,Real.cos_zero]
    exact Real.cos_le_one _

/-- All positions are in units of 1/D and frequencies are in hundredths. -/
def D : ℕ := 1024000
def N : ℕ := 100*D
def weight : ℕ := 40320*N^8

private def positivePart (n : ℕ) : ℕ := 2*weight + 1680*n^4*N^4 + n^8
private def negativePart (n : ℕ) : ℕ := 20160*n^2*N^6 + 56*n^6*N^2

/-- Integer upper bound for weight times (1 + cos). -/
def majorant (n : ℕ) : ℕ := positivePart n - negativePart n

theorem D_pos : 0 < (D:ℝ) := by norm_num [D]
theorem weight_pos : 0 < (weight:ℝ) := by
  have : 0 < D := by decide
  unfold weight N
  positivity

private theorem integer_bound (n : ℕ) :
    (weight:ℝ) * (1 + Real.cos ((n:ℝ)/N)) ≤ (majorant n:ℝ) := by
  have pn : (0:ℝ) < N := by norm_num [N,D]
  have h : (positivePart n:ℝ) ≤ (majorant n:ℝ) + (negativePart n:ℝ) := by
    exact_mod_cast (show positivePart n ≤ majorant n + negativePart n by unfold majorant; omega)
  calc
    _ ≤ (weight:ℝ) * (1 + ∑ k ∈ Finset.range 5, term ((n:ℝ)/N) k) :=
      mul_le_mul_of_nonneg_left (by gcongr; exact taylor (by positivity)) weight_pos.le
    _ = (positivePart n:ℝ) - (negativePart n:ℝ) := by
      unfold positivePart negativePart weight
      push_cast
      norm_num [Finset.sum_range_succ,term,Nat.factorial]
      field_simp
      ring
    _ ≤ _ := sub_le_iff_le_add.mpr h

def intervalBound (x X a b : ℕ) : ℕ := majorant (min (a*x) (628*D - b*X))

def Within (m M : ℕ) (x : ℝ) : Prop := (m:ℝ) ≤ D*x ∧ D*x ≤ (M:ℝ)
def Frequency (a b : ℕ) (r : ℝ) : Prop := (a:ℝ) ≤ 100*r ∧ 100*r ≤ (b:ℝ)

theorem interval_bound {x X a b : ℕ} {u r : ℝ} (hu : Within x X u) (hr : Frequency a b r) :
    (weight:ℝ) * (1 + Real.cos (r*u)) ≤ (intervalBound x X a b : ℝ) := by
  let n := min (a*x) (628*D - b*X)
  have pd := D_pos
  have pn : (0:ℝ) < N := by rw [N]; push_cast; positivity
  have low : (n:ℝ) / N ≤ r*u := by
    apply (div_le_iff₀ pn).mpr
    calc
      _ ≤ (a:ℝ)*x := by exact_mod_cast (min_le_left (a*x) (628*D - b*X))
      _ ≤ (100*r)*(D*u) := mul_le_mul hr.1 hu.1 (by positivity) ((Nat.cast_nonneg _).trans hr.1)
      _ = _ := by rw [N]; push_cast; ring
  have high : (n:ℝ) / N ≤ max 0 (2*Real.pi-r*u) := by
    by_cases h : b*X ≤ 628*D
    · refine le_trans ?_ (le_max_right _ _)
      apply (div_le_iff₀ pn).mpr
      have q : r*u*N ≤ (b:ℝ)*X := by
        calc
          _ = (100*r)*(D*u) := by rw [N]; push_cast;ring
          _ ≤ _ := mul_le_mul hr.2 hu.2 ((Nat.cast_nonneg _).trans hu.1) (by positivity)
      have bound : (n:ℝ) ≤ ((628*D - b*X:ℕ) : ℝ) := by exact_mod_cast (min_le_right (a*x) (628*D - b*X))
      rw [Nat.cast_sub h] at bound
      push_cast at bound
      have pi : 628 * (D:ℝ) ≤ 2*Real.pi*N := by
        rw [N]
        push_cast
        nlinarith only [mul_le_mul_of_nonneg_right Real.pi_gt_d2.le pd.le]
      linarith only [bound,q,pi]
    · have h0 : n = 0 := by simp [n,Nat.sub_eq_zero_of_le (le_of_not_ge h)]
      rw [h0,Nat.cast_zero,zero_div]
      exact le_max_left _ _
  exact (mul_le_mul_of_nonneg_left (add_le_add_right
    (fold_angle (by positivity) low high) _) weight_pos.le).trans (integer_bound n)

end Matheron.FourRays
