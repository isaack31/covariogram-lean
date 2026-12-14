import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

open Filter Set
open scoped Topology
noncomputable section
namespace Matheron.Slice

/-- A nonzero residual quotient with the parity forced by reflection
can have only an even quadratic denominator with positive constant term.
The identity is required at real roots too, including a double root at zero. -/
theorem corner_denominator {a b c p q : ℝ} (ha : 0 < a) {r : ℝ → ℝ}
    (hr : AnalyticOnNhd ℝ r univ) (ne : ∃ t, r t ≠ 0)
    (eq : ∀ t, (a*t^2 + b*t + c) * r t = p*t + q)
    (sym : (∀ t, r (-t) = r t) ∨ ∀ t, r (-t) = -r t) :
    b = 0 ∧ 0 < c := by
  have nz : p = 0 → q = 0 → False := by
    intro hp hq
    have e : ∃ t : ℝ, a*t^2 + b*t + c ≠ 0 := by
      by_contra! h
      linarith [h 0, h 1, h (-1)]
    obtain ⟨x,hx⟩ := e
    have ht : Continuous (fun t : ℝ => a*t^2 + b*t + c) := by fun_prop
    have he : r =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [ht.continuousAt.eventually_ne hx] with t h
      exact (mul_eq_zero.mp (by simpa only [hp,hq,zero_mul,add_zero] using eq t)).resolve_left h
    obtain ⟨t,nt⟩ := ne
    exact nt (congrFun (hr.eq_of_eventuallyEq analyticOnNhd_const he) t)
  have hc : 0 < c := by
    by_contra! h
    let d := b^2 - 4*a*c
    have hd : 0 ≤ d := sub_nonneg.mpr (le_trans
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) h) (sq_nonneg _))
    have root (s : ℝ) (hs : s^2 = d) : p*((-b+s)/(2*a)) + q = 0 := by
      rw [← eq, show a*((-b+s)/(2*a))^2 + b*((-b+s)/(2*a)) + c = 0 by
        field_simp
        dsimp [d] at hs
        nlinarith, zero_mul]
    rcases hd.eq_or_lt with he|hl
    · have hb : b = 0 := by
        have hprod := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4*a by positivity) h
        dsimp [d] at he
        nlinarith
      have h0 : c = 0 := by
        dsimp [d] at he
        rw [hb] at he
        nlinarith
      have hq : q = 0 := by simpa [hb,h0] using (eq 0).symm
      have ct : Continuous (fun t => a*t*r t) :=
        (continuous_const.mul continuous_id).mul (continuousOn_univ.mp hr.continuousOn)
      have all : (fun t => a*t*r t) =ᶠ[𝓝[≠] (0 : ℝ)] (fun _ => p) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        apply mul_left_cancel₀ (show t ≠ 0 from ht)
        have e := eq t
        rw [h0,hb,hq] at e
        linear_combination e
      have z := tendsto_nhds_unique (ct.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' all.symm)
      exact nz (by simpa using z.symm) hq
    · have e := root (Real.sqrt d) (Real.sq_sqrt hd)
      have f := root (-Real.sqrt d) (by rw [neg_sq,Real.sq_sqrt hd])
      have hp : p = 0 := by
        apply (mul_eq_zero.mp (show p*Real.sqrt d = 0 from ?_)).resolve_right
          (Real.sqrt_pos.mpr hl).ne'
        field_simp at e f
        linarith
      exact nz hp (by simpa [hp] using e)
  refine ⟨?_,hc⟩
  rcases sym with he|ho
  · have cross (t : ℝ) : p*a*t^2 + p*c - q*b = 0 ∨ t = 0 := by
      rw [← mul_eq_zero]
      have h := eq (-t)
      rw [he] at h
      linear_combination ((a*t^2 + b*t + c)/2) * h - ((a*t^2 - b*t + c)/2) * (eq t)
    have h₁ := (cross 1).resolve_right one_ne_zero
    have h₂ := (cross 2).resolve_right (by norm_num)
    have hp : p = 0 := (mul_eq_zero.mp (show p*a = 0 by linarith)).resolve_right ha.ne'
    rw [hp] at h₁
    exact (mul_eq_zero.mp (show q*b = 0 by linarith)).resolve_left (nz hp)
  · have z : r 0 = 0 := by
      have h := ho 0
      rw [neg_zero] at h
      linarith
    have hq : q = 0 := by simpa [z] using (eq 0).symm
    have f := eq (-1)
    rw [ho] at f
    have pb : p*b = 0 := by
      have g := eq 1
      rw [hq] at f g
      linear_combination ((a+b+c)/2)*f + ((a-b+c)/2)*g
    exact (mul_eq_zero.mp pb).resolve_left (fun hp => nz hp hq)

end Matheron.Slice
