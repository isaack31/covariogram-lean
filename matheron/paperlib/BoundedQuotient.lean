import QuotientCircle

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate BigOperators
noncomputable section
namespace Matheron.Liu

open Complex

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ W] in
theorem good_circle {x : W} {g : W → ℂ} (hg : AnalyticAt ℂ g x)
    (ne : ∃ᶠ y in 𝓝 x, g y ≠ 0) {P : W → Prop} (hp : ∀ᶠ y in 𝓝 x, P y) :
    ∃ (e : W) (r : ℝ), 0 < r ∧ (∀ z ∈ sphere (0:ℂ) r, g (x + z • e) ≠ 0) ∧
      ∀ᶠ y in 𝓝 x, ∀ z ∈ closedBall (0:ℂ) r, P (y + z • e) := by
  have t := tube_eventually (x := x) (isCompact_closedBall (0:ℂ) 2)
    (p := fun p => AnalyticAt ℂ g (x + p.2 • (p.1 - x))) (by
      intro z _
      have d : Continuous (fun p : W × ℂ => x + p.2 • (p.1 - x)) := by fun_prop
      exact (d.tendsto (x,z)).eventually (by simpa using hg.eventually_analyticAt))
  obtain ⟨y,hy,ay⟩ := (ne.and_eventually t).exists
  let e := y-x
  have a : AnalyticOnNhd ℂ (fun z : ℂ => g (x + z • e)) (ball 0 2) :=
    fun z hz => (ay z (ball_subset_closedBall hz)).comp_of_eq
      (show AnalyticAt ℂ (fun w : ℂ => x + w • e) z by fun_prop) rfl
  have nn := (a 0 (mem_ball_self (by norm_num))).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (by
      intro h
      have q := a.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := (0:ℂ)))
        (convex_ball (0:ℂ) 2).isPreconnected (mem_ball_self (by norm_num)) h
      have z := q (show (1:ℂ) ∈ ball (0:ℂ) 2 by simp)
      exact hy (by simpa [e] using z))
  obtain ⟨r,hr,l⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp nn)
  have d : Continuous (fun p : W × ℂ => p.1 + p.2 • e) := by fun_prop
  have h := (d.tendsto (x,0)).eventually (show ∀ᶠ w in 𝓝 (x + (0:ℂ) • e), P w by simpa)
  obtain ⟨A,hA,B,hB,sub⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨s,hs,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hB
  let R := min (r/2) s
  have p : 0 < R := by unfold R; positivity
  refine ⟨e,R,p,fun z hz => ?_, ?_⟩
  · have eq := mem_sphere_zero_iff_norm.mp hz
    exact l (show z ∈ ball 0 r by rw [mem_ball_zero_iff, eq]; unfold R; grind)
      (show z ≠ 0 from norm_pos_iff.mp (eq.symm ▸ p))
  · filter_upwards [hA] with v hv z hz
    exact @sub (v,z) ⟨hv,hsub (closedBall_subset_closedBall (min_le_right _ _) hz)⟩

/-- Bounded quotients of analytic functions extend across a nonzero
denominator germ. The Cauchy circle is fixed as the base point varies. -/
theorem extend_quotient {x : W} {f g : W → ℂ} (hf : AnalyticAt ℂ f x)
    (hg : AnalyticAt ℂ g x) (ne : ∃ᶠ y in 𝓝 x, g y ≠ 0) {B : ℝ}
    (bd : ∀ᶠ y in 𝓝 x, g y ≠ 0 → ‖f y / g y‖ ≤ B) :
    ∃ u : W → ℂ, AnalyticAt ℂ u x ∧ ∀ᶠ y in 𝓝 x, g y ≠ 0 → u y = f y / g y := by
  obtain ⟨e,r,hr,hs,h⟩ := good_circle hg ne (hf.eventually_analyticAt.and
    (hg.eventually_analyticAt.and (eventually_eventually_nhds.mpr bd)))
  let L : W × ℂ → W := fun p => p.1 + p.2 • e
  let F : W × ℂ → ℂ := fun p => p.2⁻¹ * (f (L p) / g (L p))
  have a : AnalyticAt ℂ (fun y => ∮ z in C(0,r), F (y,z)) x := by
    apply TauCeti.analyticAt_circleIntegral
    intro z hz
    rw [abs_of_pos hr] at hz
    have H := h.self_of_nhds z (sphere_subset_closedBall hz)
    have l : AnalyticAt ℂ L (x,z) := analyticAt_fst.add (analyticAt_snd.smul (analyticAt_const (v := e)))
    have z0 : z ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hz]; exact hr)
    exact (analyticAt_snd.inv z0).mul ((H.1.comp_of_eq l rfl).div (H.2.1.comp_of_eq l rfl) (hs z hz))
  have s := tube_eventually (x := x) (isCompact_sphere (0:ℂ) r)
    (p := fun p => g (L p) ≠ 0) (by
      intro z hz
      have d : Continuous L := by unfold L; fun_prop
      exact (d.tendsto (x,z)).eventually ((h.self_of_nhds z (sphere_subset_closedBall hz)).2.1.continuousAt.eventually_ne (hs z hz)))
  refine ⟨_, (analyticAt_const (v := (2 * (Real.pi : ℂ) * I)⁻¹)).fun_mul a, ?_⟩
  filter_upwards [h,s] with y hy sy gy
  let p := fun z : ℂ => y + z • e
  have q (z : ℂ) : AnalyticAt ℂ p z := by unfold p; fun_prop
  have H := cauchy_bounded_quotient (f := f ∘ p) (g := g ∘ p) hr
    (fun z hz => (hy z hz).1.comp_of_eq (q z) rfl) (fun z hz => (hy z hz).2.1.comp_of_eq (q z) rfl)
    sy (by simpa [p]) (B := max B 0) (by
      intro z hz
      filter_upwards [(q z).continuousAt.eventually (hy z hz).2.2] with t ht
      by_cases h0 : g (p t) = 0
      · simp [h0]
      · exact (ht h0).trans (le_max_left _ _))
  simp only [Function.comp_apply, show p 0 = y by simp [p]] at H
  exact H

end Matheron.Liu
