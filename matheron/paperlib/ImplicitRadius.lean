import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-! The simple positive zero varies analytically. The scale only needs
to be continuous. We use it to identify the local implicit solutions. -/
open Set Real Filter
open scoped ContDiff Topology
noncomputable section
namespace Matheron.FourRays

private theorem invertible_real (L : ℝ →L[ℝ] ℝ) (ne : L 1 ≠ 0) : L.IsInvertible := by
  have eq (s : ℝ) : L s = s * L 1 := by simpa using L.map_smul s (1:ℝ)
  let e : ℝ ≃L[ℝ] ℝ :=
    { toLinearMap := L.toLinearMap
      invFun := fun y => y / L 1
      left_inv := fun y => by change L y / L 1 = y; rw [eq y,mul_div_cancel_right₀ _ ne]
      right_inv := fun y => by change L (y/L 1) = y; rw [eq (y/L 1),div_mul_cancel₀ _ ne]
      continuous_toFun := L.continuous
      continuous_invFun := continuous_id.div_const _ }
  exact ⟨e,rfl⟩

/-- A zero in a continuously varying open interval is locally the
implicit branch as soon as it is unique there. -/
theorem analytic_branch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U : Set E} (op : IsOpen U) {F : E × ℝ → ℝ} {r h : E → ℝ} {a b : ℝ}
    (an : AnalyticOnNhd ℝ F univ) (cont : Continuous h)
    (data : ∀ t ∈ U, r t * h t ∈ Ioo a b ∧ F (t,r t) = 0 ∧
      deriv (fun v => F (t,v)) (r t) ≠ 0 ∧
      ∀ v, v * h t ∈ Ioo a b → F (t,v) = 0 → v = r t) :
    AnalyticOnNhd ℝ r U := by
  intro t ht
  obtain ⟨inside,zero,ne,_⟩ := data t ht
  have af := an (t,r t) (mem_univ _)
  have cd : ContDiffAt ℝ ω F (t,r t) := af.contDiffAt
  have nz : (ω : ℕ∞ω) ≠ 0 := by simp
  have inv : (fderiv ℝ F (t,r t) ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    have line := (hasDerivAt_const (r t) t).prodMk (hasDerivAt_id' (r t))
    have eq : deriv (fun v => F (t,v)) (r t) = fderiv ℝ F (t,r t) (0,1) :=
      (af.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (r t) line rfl).deriv
    exact invertible_real _ (eq ▸ ne : fderiv ℝ F (t,r t) (0,1) ≠ 0)
  let g := cd.implicitFunction nz inv
  have ag : AnalyticAt ℝ g t := (cd.contDiffAt_implicitFunction nz inv).analyticAt
  have atZero : g t = r t := cd.implicitFunction_apply_self nz inv
  have int : ∀ᶠ y in 𝓝 t, g y * h y ∈ Ioo a b :=
    (ag.continuousAt.mul cont.continuousAt).eventually
      (isOpen_Ioo.mem_nhds (by rw [Pi.mul_apply,atZero]; exact inside))
  apply ag.congr
  filter_upwards [op.mem_nhds ht,int,cd.eventually_apply_implicitFunction nz inv] with y hu hy ey
  exact (data y hu).2.2.2 _ hy (ey.trans zero)

theorem analytic_radius {F : ℝ × ℝ → ℝ} {r h : ℝ → ℝ}
    (an : AnalyticOnNhd ℝ F univ) (cont : Continuous h)
    (data : ∀ t, r t * h t ∈ Ioo π (2*π) ∧ F (t,r t) = 0 ∧
      deriv (fun v => F (t,v)) (r t) ≠ 0 ∧
      ∀ v, v * h t ∈ Ioo π (2*π) → F (t,v) = 0 → v = r t) :
    AnalyticOnNhd ℝ r univ := by
  exact analytic_branch isOpen_univ an cont (fun t _ => data t)

/-- Information in the variable normalized by the support function. -/
def SimpleRay (f : ℝ → ℝ) (h r : ℝ) : Prop :=
  r*h ∈ Ioo π (2*π) ∧ f r = 0 ∧ deriv f r < 0 ∧
  ∀ v, v*h ∈ Ioo 0 (2*π) → f v = 0 → v = r

theorem unscale {f : ℝ → ℝ} {h z : ℝ} (p : 0 < h) (hz : z ∈ Ioo π (2*π))
    (h0 : f (z/h) = 0) (hd : deriv (fun w => f (w/h)) z < 0)
    (hu : ∀ u ∈ Ioo (0:ℝ) (2*π), f (u/h) = 0 → u = z) : SimpleRay f h (z/h) := by
  refine ⟨by rwa [div_mul_cancel₀ _ p.ne'],h0,?_,?_⟩
  · have d := (differentiableAt_of_deriv_ne_zero hd.ne).hasDerivAt
    have g := d.comp_of_eq (z/h) (hasDerivAt_mul_const h) (div_mul_cancel₀ z p.ne').symm
    have eq : deriv f (z/h) = deriv (fun w => f (w/h)) z * h := by
      simpa only [Function.comp_def,mul_div_cancel_right₀ _ p.ne'] using g.deriv
    exact eq.trans_lt (mul_neg_of_neg_of_pos hd p)
  · intro v hv hzero
    apply (eq_div_iff p.ne').mpr
    apply hu (v*h) hv
    rwa [mul_div_cancel_right₀ _ p.ne']

end Matheron.FourRays
