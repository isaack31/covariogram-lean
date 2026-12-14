import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Ring

open Set Filter
open scoped ComplexConjugate Topology
namespace Matheron

/-- The two cross terms are identical when the second interval is reflected. -/
theorem graph_defect (a b c d : ℂ) :
    ‖a*c-b*d‖^2 - ‖a*conj d-b*conj c‖^2 =
      (‖a‖^2 - ‖b‖^2) * (‖c‖^2 - ‖d‖^2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Once the graph transforms are known, the same factor works at
every frequency. A pointwise choice of factor would not suffice. -/
theorem graph_modulus_alternative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [PreconnectedSpace E] {a b c d : E → ℂ}
    (h₁ : AnalyticOnNhd ℝ (fun x => ‖a x‖^2 - ‖b x‖^2) univ)
    (h₂ : AnalyticOnNhd ℝ (fun x => ‖c x‖^2 - ‖d x‖^2) univ)
    (eq : ∀ x, ‖a x*c x-b x*d x‖^2 = ‖a x*conj (d x)-b x*conj (c x)‖^2) :
    (∀ x, ‖a x‖^2 = ‖b x‖^2) ∨ ∀ x, ‖c x‖^2 = ‖d x‖^2 := by
  by_cases h : ∀ x, ‖a x‖^2 = ‖b x‖^2
  · exact Or.inl h
  push Not at h
  obtain ⟨x,hx⟩ := h
  have nz := (h₁ x (mem_univ _)).continuousAt.eventually_ne (sub_ne_zero.mpr hx)
  have localEq : (fun y => ‖c y‖^2 - ‖d y‖^2) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [nz] with y hy
    exact (mul_eq_zero.mp ((graph_defect _ _ _ _).symm.trans (sub_eq_zero.mpr (eq y)))).resolve_left hy
  exact Or.inr fun y => sub_eq_zero.mp
    (congrFun (h₂.eq_of_eventuallyEq analyticOnNhd_const localEq) y)

end Matheron
