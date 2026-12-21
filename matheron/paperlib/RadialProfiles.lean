import ConcaveChord
import ImplicitRadius

/-! A canonical first radius, defined by the transform itself. -/
open Set Real Matheron.Corner
noncomputable section
namespace Matheron.FourRays

def firstRadius (Z : ℝ → ℂ) : ℝ := sInf {r | 0 < r ∧ Z r = 0}

/-- The factor from changing coordinates can be absorbed into the profile. -/
def HasProfile (Z : ℝ → ℂ) (h : ℝ) : Prop :=
  0 < h ∧ ∃ p, RegularChord p ∧ ∀ z, Z (z/h) = ↑(profileRay p z)

variable {Z : ℝ → ℂ} {h : ℝ}

theorem HasProfile.first (hp : HasProfile Z h) :
    SimpleRay (fun v => (Z v).re) h (firstRadius Z) ∧ Z (firstRadius Z) = 0 := by
  obtain ⟨pos,p,reg,eq⟩ := hp
  obtain ⟨z,hz,h0,hd,hu⟩ := reg.first_zero
  have zero : Z (z/h) = 0 := by rw [eq,h0,Complex.ofReal_zero]
  have rwF : (fun w => (Z (w/h)).re) = profileRay p := by
    funext w
    rw [eq,Complex.ofReal_re]
  have s : SimpleRay (fun v => (Z v).re) h (z/h) := by
    refine unscale pos hz (by rw [zero,Complex.zero_re]) ?_ ?_
    · rwa [rwF]
    · intro u hint e
      rw [eq,Complex.ofReal_re] at e
      exact hu u hint e
  have least : IsLeast {r | 0 < r ∧ Z r = 0} (z/h) := by
    refine ⟨⟨div_pos (pi_pos.trans hz.1) pos,zero⟩,?_⟩
    rintro v ⟨pv,hv⟩
    by_contra! hlt
    have low : v*h < 2*π := (mul_lt_mul_of_pos_right hlt pos).trans s.1.2
    exact hlt.ne (s.2.2.2 v ⟨mul_pos pv pos,low⟩ (congrArg Complex.re hv))
  unfold firstRadius
  rw [least.csInf_eq]
  exact ⟨s,zero⟩

theorem analytic_first {A : ℝ → ℝ → ℂ} {h : ℝ → ℝ} (cont : Continuous h)
    (an : AnalyticOnNhd ℝ (fun z : ℝ × ℝ => (A z.1 z.2).re) univ)
    (profiles : ∀ t, HasProfile (A t) (h t)) :
    AnalyticOnNhd ℝ (fun t => firstRadius (A t)) univ := by
  apply analytic_radius an cont
  intro t
  obtain ⟨inside,zero,neg,uniq⟩ := (profiles t).first.1
  exact ⟨inside,zero,neg.ne,fun v hv => uniq v ⟨pi_pos.trans hv.1,hv.2⟩⟩

/-- A sign comparison up to the second positive multiple of π. An upper
test beyond that interval is automatic. -/
theorem HasProfile.bracket (hp : HasProfile Z h) {t : ℝ} (pt : 0 < t) :
    (t*h < 2*π → 0 ≤ (Z t).re → t ≤ firstRadius Z) ∧
    ((t*h < 2*π → (Z t).re ≤ 0) → firstRadius Z ≤ t) := by
  have inside := hp.first.1.1
  have zero := hp.first.2
  obtain ⟨pos,p,reg,eq⟩ := hp
  have rep (v : ℝ) : (Z v).re = profileRay p (v*h) := by
    simpa only [mul_div_cancel_right₀ _ pos.ne',Complex.ofReal_re] using
      congrArg Complex.re (eq (v*h))
  have ez : (firstRadius Z*h)^2*profileRay p (firstRadius Z*h)/(2*sin (firstRadius Z*h)) = 0 := by
    rw [← rep,zero,Complex.zero_re,mul_zero,zero_div]
  obtain ⟨small,strict⟩ := reg.sign_data
  have hs (ht : t*h ∈ Ioo π (2*π)) : 2*sin (t*h) ≤ 0 := by
    have s := sin_pos_of_pos_of_lt_pi (sub_pos.mpr ht.1) (by linarith only [ht.2])
    rw [sin_sub_pi,neg_pos] at s
    exact mul_nonpos_of_nonneg_of_nonpos zero_le_two s.le
  rw [rep t]
  constructor
  · intro ht nn
    by_contra! l
    have ll := mul_lt_mul_of_pos_right l pos
    have hv : t*h ∈ Ioo π (2*π) := ⟨inside.1.trans ll,ht⟩
    exact (strict inside hv ll).not_ge ((div_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (sq_nonneg _) nn) (hs hv)).trans_eq ez.symm)
  · intro neg
    by_contra! l
    have ll := mul_lt_mul_of_pos_right l pos
    have ht := ll.trans inside.2
    have nn := neg ht
    rcases le_or_gt (t*h) π with low|hi
    · exact (small _ ⟨mul_pos pt pos,low⟩).not_ge nn
    have hv : t*h ∈ Ioo π (2*π) := ⟨hi,ht⟩
    exact (strict hv inside ll).not_ge (ez.le.trans
      (div_nonneg_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) nn) (hs hv)))

end Matheron.FourRays
