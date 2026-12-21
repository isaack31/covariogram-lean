import TurnBranches
import JoinTurns
import ImplicitRadius
import HarmonicLift

/-! A count of one selects an analytic zero on a neighborhood of a
connected set of complex parameters, including its endpoints. -/
open Set Metric Filter Matheron.Liu
open scoped Topology ContDiff
noncomputable section
namespace Matheron.DoubleTilt.Turn

theorem simple_of_count_order {f : ℂ → ℂ} {z : ℂ} (an : Differentiable ℂ f)
    (one : analyticOrderNatAt f z = 1) : deriv f z ≠ 0 := by
  have fin : analyticOrderAt f z ≠ ⊤ := by
    intro e
    simp [analyticOrderNatAt,e] at one
  obtain ⟨g,ag,nz,eq⟩ := ((an.analyticAt z).analyticOrderNatAt_eq_iff fin).mp one
  have same : f =ᶠ[𝓝 z] ((fun t => t-z) * g) := by
    simpa only [EventuallyEq,Pi.mul_apply,pow_one,smul_eq_mul] using eq
  have d := ((hasDerivAt_id' z).sub_const z).mul ag.differentiableAt.hasDerivAt
  rw [same.deriv_eq,d.deriv,sub_self,zero_mul,one_mul,add_zero]
  exact nz

private theorem invertible_complex (L : ℂ →L[ℂ] ℂ) (ne : L 1 ≠ 0) : L.IsInvertible := by
  have eq (s : ℂ) : L s = s * L 1 := by simpa using L.map_smul s (1:ℂ)
  let e : ℂ ≃L[ℂ] ℂ :=
    { toLinearMap := L.toLinearMap
      invFun := fun y => y / L 1
      left_inv := fun y => by change L y / L 1 = y; rw [eq y,mul_div_cancel_right₀ _ ne]
      right_inv := fun y => by change L (y/L 1) = y; rw [eq (y/L 1),div_mul_cancel₀ _ ne]
      continuous_toFun := L.continuous
      continuous_invFun := continuous_id.div_const _ }
  exact ⟨e,rfl⟩

theorem joint_analytic {F : ℂ × ℂ → ℂ} (d : Differentiable ℂ F) (x : ℂ × ℂ) :
    AnalyticAt ℂ F x := by
  let e := (Module.finBasis ℂ (ℂ × ℂ)).equivFunL
  have a : AnalyticAt ℂ (F ∘ e.symm) (e x) := by
    refine (d.continuous.comp e.symm.continuous).continuousOn.analyticAt_of_differentiableAt_update
      (s := univ) univ_mem ?_
    intro y _ i
    exact ((d _).comp _ (e.symm.differentiableAt.comp _
      (show DifferentiableAt ℂ (fun z => Function.update y i z) (y i) by
        apply differentiableAt_pi.mpr
        intro j
        by_cases h : j = i
        · subst j; simp
        simp [Function.update_of_ne h])))
  have eq : (F ∘ e.symm) ∘ e = F := by ext v; simp
  exact eq ▸ a.comp (e.analyticAt x)

variable {A : ℂ → ℂ → ℂ} {R : ℝ} {S : Set ℂ}

private theorem root_data (pr : 0 < R) {f : ℂ → ℂ} (df : Differentiable ℂ f)
    (free : ∀ z ∈ sphere (0:ℂ) R, f z ≠ 0) (one : count f R = 1) :
    ∃ z ∈ ball (0:ℂ) R, f z = 0 ∧ deriv f z ≠ 0 ∧
      ∀ u ∈ ball (0:ℂ) R, f u = 0 → u = z := by
  obtain ⟨z,⟨hz,hit⟩,un⟩ := unique_in_disk df pr free one
  have inside : z ∈ ball (0:ℂ) R := lt_of_le_of_ne (mem_closedBall.mp hz)
    fun e => free z (mem_sphere.mpr e) hit
  have eq : count f R = ∑ u ∈ ({z} : Finset ℂ), analyticOrderNatAt f u := by
    refine count_on (fun u hu zero => Finset.mem_singleton.mpr (un u ⟨hu,zero⟩)) ?_
    simpa using inside
  rw [one,Finset.sum_singleton] at eq
  exact ⟨z,inside,hit,simple_of_count_order df eq.symm,
    fun u hu zero => un u ⟨ball_subset_closedBall hu,zero⟩⟩

private def window (A : ℂ → ℂ → ℂ) (R : ℝ) : Set ℂ :=
  {b | (∀ z ∈ sphere (0:ℂ) R, A b z ≠ 0) ∧ count (A b) R = 1}

private theorem open_window (da : Differentiable ℂ (Function.uncurry A)) (R : ℝ) :
    IsOpen (window A R) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have clean : ∀ᶠ y in 𝓝 x, ∀ z ∈ sphere (0:ℂ) R, A y z ≠ 0 := by
    apply tube_eventually (isCompact_sphere _ _) (p := fun p => A p.1 p.2 ≠ 0)
    intro z hz
    exact (isOpen_ne_fun da.continuous continuous_const).mem_nhds (hx.1 z hz)
  obtain ⟨ε,pos,good⟩ := Metric.mem_nhds_iff.mp clean
  refine mem_of_superset (Metric.ball_mem_nhds x pos) (fun y hy => ⟨good hy,?_⟩)
  exact (count_connected (convex_ball x ε).isPreconnected da.continuous (vertical_slice da)
    (fun _ hz => good hz) hy (mem_ball_self pos)).trans hx.2

theorem analytic_single_branch (pr : 0 < R) (conn : IsPreconnected S)
    (da : Differentiable ℂ (Function.uncurry A))
    (free : ∀ b ∈ S, ∀ z ∈ sphere (0:ℂ) R, A b z ≠ 0)
    {x : ℂ} (hx : x ∈ S) (one : count (A x) R = 1) :
    ∃ a : ℂ → ℂ, AnalyticOnNhd ℂ a S ∧ ∀ b ∈ S, ∀ᶠ y in 𝓝 b,
      a y ∈ ball (0:ℂ) R ∧ A y (a y) = 0 ∧ deriv (A y) (a y) ≠ 0 ∧
        ∀ z ∈ ball (0:ℂ) R, A y z = 0 → z = a y := by
  have sub : S ⊆ window A R := fun b hb => ⟨free b hb,
    (count_connected conn da.continuous (vertical_slice da) free hb hx).trans one⟩
  have sel (b : ℂ) : ∃ w, b ∈ window A R →
      w ∈ ball (0:ℂ) R ∧ A b w = 0 ∧ deriv (A b) w ≠ 0 ∧
        ∀ z ∈ ball (0:ℂ) R, A b z = 0 → z = w := by
    by_cases h : b ∈ window A R
    · obtain ⟨w,hw⟩ := root_data pr (vertical_slice da b) h.1 h.2
      exact ⟨w,fun _ => hw⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose a pick using sel
  have op := open_window da R
  refine ⟨a,?_,fun b hb =>
    (eventually_mem_set.mpr (op.mem_nhds (sub hb))).mono fun y hy => pick y hy⟩
  intro b hb
  obtain ⟨inside,zero,ne,_⟩ := pick b (sub hb)
  have af := joint_analytic da (b,a b)
  have cd : ContDiffAt ℂ ω (Function.uncurry A) (b,a b) := af.contDiffAt
  have nz : (ω : ℕ∞ω) ≠ 0 := by simp
  have inv : (fderiv ℂ (Function.uncurry A) (b,a b) ∘L
      ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    have line := (hasDerivAt_const (a b) b).prodMk (hasDerivAt_id' (a b))
    have eq : deriv (A b) (a b) = fderiv ℂ (Function.uncurry A) (b,a b) (0,1) :=
      (af.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (a b) line rfl).deriv
    exact invertible_complex _ (eq ▸ ne : fderiv ℂ (Function.uncurry A) (b,a b) (0,1) ≠ 0)
  let g := cd.implicitFunction nz inv
  have ag : AnalyticAt ℂ g b := (cd.contDiffAt_implicitFunction nz inv).analyticAt
  have atZero : g b = a b := cd.implicitFunction_apply_self nz inv
  have int : ∀ᶠ y in 𝓝 b, g y ∈ ball (0:ℂ) R :=
    ag.continuousAt.eventually (isOpen_ball.mem_nhds (by rw [atZero]; exact inside))
  apply ag.congr
  filter_upwards [op.mem_nhds (sub hb),int,cd.eventually_apply_implicitFunction nz inv]
    with y hy hy' eq
  exact (pick y hy).2.2.2 _ hy' (eq.trans zero)

end Matheron.DoubleTilt.Turn
