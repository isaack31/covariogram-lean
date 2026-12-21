import CubicCuts
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A superlinear lower bound implies polynomial growth of the contact
intervals. The same bound compactifies the minimization problem. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact
open MeasureTheory Real

def PowerGrowth (J : Set ℝ) (φ : ℝ → ℝ) : Prop :=
  ∃ (c γ C : ℝ), 0 < c ∧ 0 < γ ∧ ∀ x ∈ J, c * |x| ^ (1+γ) - C ≤ φ x

theorem PowerGrowth.bound {J : Set ℝ} {φ : ℝ → ℝ} (g : PowerGrowth J φ) (y : ℝ) :
    ∃ (K : ℝ) (m : ℕ), ∀ T : ℝ, 1 ≤ T → ∀ s, |s| ≤ T →
      ∀ x ∈ J, φ x - s*x ≤ φ y - s*y → |x| ≤ K * T^m := by
  obtain ⟨c,γ,C,hc,hγ,low⟩ := g
  obtain ⟨m,hm⟩ := exists_nat_ge (1/γ)
  let A := |φ y + C| + 1 + |y|
  have hp : 0 < A := by unfold A; positivity
  refine ⟨1 + (A/c)^m,m,?_⟩
  intro T hT s hs x hx H
  have t := zero_lt_one.trans_le hT
  rcases le_total |x| 1 with h|h
  · exact h.trans (one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_right (by positivity)) (one_le_pow₀ hT))
  have px := zero_lt_one.trans_le h
  have sx : s*x ≤ T * |x| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hs (abs_nonneg _))
  have sy : -(s*y) ≤ T * |y| :=
    (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hs (abs_nonneg _))
  have head : |φ y+C| ≤ |φ y+C| * (T * |x|) :=
    le_mul_of_one_le_right (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hT h)
  have tail : T*|y| ≤ T*|y| * |x| :=
    le_mul_of_one_le_right (mul_nonneg t.le (abs_nonneg _)) h
  have r := low x hx
  rw [Real.rpow_add px,Real.rpow_one] at r
  have b : |x| ^ γ ≤ (A/c)*T := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    apply le_of_mul_le_mul_right _ px
    unfold A
    linarith only [r,H,sx,sy,le_abs_self (φ y + C),head,tail]
  have e : (1:ℝ) ≤ γ * m := by rw [mul_comm]; exact (div_le_iff₀ hγ).mp hm
  have u := Real.rpow_le_rpow_of_exponent_le h e
  rw [Real.rpow_one, Real.rpow_mul_natCast px.le] at u
  refine u.trans ((pow_le_pow_left₀ (Real.rpow_nonneg px.le γ) b m).trans ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

namespace SupportedPhase
variable (p : SupportedPhase) {x y r s t k : ℝ} {n m : ℕ}

theorem positive_cut (nt : p.domain.Nontrivial) : ∃ n, 0 < volume.real (p.cut n) := by
  obtain ⟨x,hx,ne⟩ := nt.exists_ne (p.atSlope 0)
  let s := (p.φ x - p.φ (p.atSlope 0) + 1) / (x - p.atSlope 0)
  have diff : p.atSlope s ≠ p.atSlope 0 := by
    intro eq
    have h := p.support s x hx
    rw [eq,show s*(x-p.atSlope 0) = _ from div_mul_cancel₀ _ (sub_ne_zero.mpr ne)] at h
    linarith
  obtain ⟨n,h⟩ := (eventually_large |s|).exists
  refine ⟨n,?_⟩
  rw [cut, Real.volume_real_Icc_of_le (p.ends n)]
  by_contra! e
  have l := p.mono (abs_le.mp h).1
  have u := p.mono (abs_le.mp h).2
  have lo := p.mono (show -(n:ℝ)^3 ≤ 0 by simp [show 0 ≤ (n:ℝ)^3 by positivity])
  have hi := p.mono (show 0 ≤ (n:ℝ)^3 by positivity)
  exact diff (by linarith)

theorem polynomial (g : PowerGrowth p.domain p.φ) :
    ∃ (C : ℝ) (k : ℕ), ∀ᶠ n in atTop, volume.real (p.cut n) ≤ C * (n:ℝ)^k := by
  obtain ⟨K,m,b⟩ := g.bound (p.atSlope 0)
  refine ⟨2*K,3*m,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have h : 1 ≤ (n:ℝ)^3 := one_le_pow₀ (by exact_mod_cast hn)
  have aux (s : ℝ) (hs : |s| ≤ (n:ℝ)^3) :=
    b _ h s hs _ (p.mem s) (by linarith only [p.support s _ (p.mem 0)])
  have he : |(n:ℝ)^3| = (n:ℝ)^3 := abs_of_nonneg (by positivity)
  have l := (abs_le.mp (aux (-(n:ℝ)^3) (le_of_eq ((abs_neg _).trans he)))).1
  have u := (abs_le.mp (aux ((n:ℝ)^3) he.le)).2
  rw [cut,Real.volume_real_Icc_of_le (p.ends n),pow_mul]
  linarith only [l,u]

end SupportedPhase

end Matheron.Contact
