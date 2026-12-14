import LensVariation
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.FieldSimp

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pair translated data with the fixed interior part of the cut kernel. -/
def cutPair (U : ℝ → E →L[ℝ] ℝ) (G : ℝ → E) (d : ℝ) : ℝ :=
  ∫ t, U (t+d) (G t)

/-- Move one difference from U to G. For uniformly continuous U the
coefficient w can be made arbitrarily small, with G fixed. -/
theorem cutPair_bound {G : ℝ → E} {U : ℝ → E →L[ℝ] ℝ}
    (bv : BoundedVariationOn G univ) (supp : HasCompactSupport G)
    (int : ∀ d : ℝ, Integrable (fun t => U (t+d) (G t)))
    {h w : ℝ} (pos : 0 ≤ h) (hw : 0 ≤ w) (step : ∀ t, ‖U (t+h) - U t‖ ≤ w) :
    |cutPair U G h + cutPair U G (-h) - 2*cutPair U G 0| ≤
      w * (h * (eVariationOn G univ).toReal) := by
  let A (t : ℝ) := U (t+h) (G t) - U t (G t)
  let B (t : ℝ) := U (t+ -h) (G t) - U t (G t)
  let g (t : ℝ) := A t + B (t+h)
  have i0 : Integrable (fun t => U t (G t)) := by simpa using int 0
  have ia : Integrable A := (int h).sub i0
  have ib : Integrable B := (int (-h)).sub i0
  have ig : Integrable g := ia.add (ib.comp_add_right h)
  have eq : cutPair U G h + cutPair U G (-h) - 2*cutPair U G 0 = ∫ t, g t := by
    unfold g
    rw [integral_add ia (ib.comp_add_right h),integral_add_right_eq_self B h]
    unfold A B cutPair
    rw [integral_sub (int h) i0,integral_sub (int (-h)) i0]
    simp only [add_zero]
    ring
  have at_t (t) : g t = (U (t+h) - U t) (G t - G (t+h)) := by
    simp only [g,A,B,add_neg_cancel_right,sub_apply,map_sub]
    ring
  obtain ⟨r,ext⟩ := supp.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
  let R := |r|+1
  have hR : 0 < R := by unfold R;positivity
  have zero (t) (l : R ≤ |t|) : G t = 0 := by
    by_contra ne
    have mem : t ∈ tsupport G := subset_tsupport G ne
    have bound : |t| ≤ r := by simpa using ext t mem
    unfold R at l
    linarith only [bound,l,le_abs_self r]
  rw [eq]
  apply integral_le_bv_shift bv (show -R-h ≤ R by linarith) pos hw ig
  · intro t ht
    rw [at_t]
    have same : G t = G (t+h) := by
      by_cases i : -R-h < t
      · have j : R < t := lt_of_not_ge (fun l => ht ⟨i,l⟩)
        exact (zero t (j.le.trans (le_abs_self _))).trans
          (zero _ ((show R ≤ t+h by linarith).trans (le_abs_self _))).symm
      · exact (zero t ((show R ≤ -t by linarith).trans (neg_le_abs _))).trans
          (zero _ ((show R ≤ -(t+h) by linarith).trans (neg_le_abs _))).symm
    rw [same,sub_self,map_zero]
  · intro t
    rw [at_t,← Real.norm_eq_abs,dist_eq_norm]
    exact ((U (t+h) - U t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (step t) (norm_nonneg _))

/-- The derivative of an even function is odd wherever both derivatives exist. -/
private theorem derivative_reflect {J : ℝ → ℝ} (sym : ∀ t, J (-t) = J t)
    {t a b : ℝ} (p : HasDerivAt J a t) (q : HasDerivAt J b (-t)) : a+b = 0 := by
  have u := q.comp t (hasDerivAt_id' t).neg
  have v : (J ∘ fun x => -x) = J := funext sym
  rw [v] at u
  linarith only [p.unique u]

/-- A positive first-order jump cannot be cancelled by the BV
interior once the end strips vanish near zero. -/
theorem no_cut_jump {G : ℝ → E} {U : ℝ → E →L[ℝ] ℝ}
    (bv : BoundedVariationOn G univ) (supp : HasCompactSupport G)
    (cont : UniformContinuous U)
    (int : ∀ d : ℝ, Integrable (fun t => U (t+d) (G t)))
    {J A : ℝ → ℝ} (sym : ∀ t, J (-t) = J t)
    (der : ∀ᶠ d in 𝓝 (0:ℝ), HasDerivAt J (-(A d + cutPair U G d)) d)
    {c : ℝ} (pc : 0 < c)
    (edge : ∀ᶠ h in 𝓝[>] (0:ℝ), c*h ≤ A h + A (-h) - 2*A 0) : False := by
  let T := (eVariationOn G univ).toReal
  have nt : 0 ≤ T := ENNReal.toReal_nonneg
  let w := c / (T+1)
  have wp : 0 < w := by unfold w;positivity
  have small : w*T < c := by
    unfold w
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith only [pc]
  obtain ⟨δ,pδ,step⟩ := Metric.uniformContinuous_iff.mp cont w wp
  have positive : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
  have refl : Tendsto (fun h : ℝ => -h) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousWithinAt (x := (0:ℝ)) (s := Ioi 0)).tendsto
  have near : ∀ᶠ h in 𝓝[>] (0:ℝ), h < δ := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pδ)
  obtain ⟨h,ph,lt,lo,dh,dn⟩ := (positive.and (near.and (edge.and
    ((der.filter_mono nhdsWithin_le_nhds).and (refl.eventually der))))).exists
  have jump := cutPair_bound bv supp int ph.le wp.le (fun t => by
    rw [← dist_eq_norm]
    exact (step (show dist (t+h) t < δ by simpa [Real.dist_eq,abs_of_pos ph] using lt)).le)
  have bound : w*(h*T) < c*h := by
    rw [mul_comm h T,← mul_assoc]
    exact mul_lt_mul_of_pos_right small ph
  have opp := derivative_reflect sym dh dn
  have d0 := der.self_of_nhds
  have at0 := derivative_reflect sym d0 (show HasDerivAt J (-(A 0 + cutPair U G 0)) (-0) from
    by rw [neg_zero];exact d0)
  linarith only [lo,(abs_le.mp jump).1,bound,opp,at0]

end Matheron.Fibre.Modes.Horizontal
