import LocalModels
import TauCeti.Analysis.Polynomial.GCD
import TauCeti.Analysis.Contour.Argument.PowerSum

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate BigOperators
noncomputable section
namespace Matheron.Liu

open Complex

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- A local condition on a compact fibre persists for parameters close to x. -/
theorem tube_eventually {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {s : Set Y} (hs : IsCompact s) {p : X × Y → Prop}
    (h : ∀ z ∈ s, ∀ᶠ u in 𝓝 (x,z), p u) : ∀ᶠ y in 𝓝 x, ∀ z ∈ s, p (y,z) := by
  have sub : ({x} : Set X) ×ˢ s ⊆ interior {u | p u} := by
    rintro ⟨y,z⟩ ⟨(rfl : y = x),hz⟩
    exact mem_interior_iff_mem_nhds.mpr (h z hz)
  obtain ⟨A,B,ha,_,ax,bb,k⟩ :=
    generalized_tube_lemma isCompact_singleton hs isOpen_interior sub
  filter_upwards [ha.mem_nhds (ax (mem_singleton x))] with y hy z hz
  exact interior_subset (@k (y,z) ⟨hy,bb hz⟩)

theorem nonzero_near {x : W} {g : W → ℂ} (hg : AnalyticAt ℂ g x)
    (ne : ∃ᶠ y in 𝓝 x, g y ≠ 0) : ∀ᶠ z in 𝓝 x, ∃ᶠ y in 𝓝 z, g y ≠ 0 := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hg.eventually_analyticAt
  have a : AnalyticOnNhd ℂ g (ball x r) := fun _ h' => h h'
  filter_upwards [ball_mem_nhds x hr] with z hz
  intro hn
  have e := a.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := (0:ℂ)))
    (convex_ball x r).isPreconnected hz (hn.mono fun _ hy => not_not.mp hy)
  exact ne ((eventually_mem_set.mpr (ball_mem_nhds x hr)).mono fun _ hy => not_not.mpr (e hy))

theorem cauchy_bounded_quotient {f g : ℂ → ℂ} {r B : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (hg : AnalyticOnNhd ℂ g (closedBall 0 r))
    (hs : ∀ z ∈ sphere (0:ℂ) r, g z ≠ 0) (h0 : g 0 ≠ 0)
    (hb : ∀ z ∈ closedBall (0:ℂ) r, ∀ᶠ u in 𝓝 z, ‖f u / g u‖ ≤ B) :
    (2 * (Real.pi : ℂ) * I)⁻¹ * (∮ z in C(0,r), z⁻¹ * (f z / g z)) = f 0 / g 0 := by
  let q := f / g
  let u := toMeromorphicNFOn q (closedBall 0 r)
  have m : MeromorphicOn q (closedBall 0 r) := hf.meromorphicOn.div hg.meromorphicOn
  have a : AnalyticOnNhd ℂ u (closedBall 0 r) := by
    intro z hz
    apply ((meromorphicNFOn_toMeromorphicNFOn q _ hz).meromorphicOrderAt_nonneg_iff_analyticAt).mp
    rw [meromorphicOrderAt_toMeromorphicNFOn m hz]
    by_contra! h
    have H := tendsto_norm_atTop_iff_cobounded.mpr (tendsto_cobounded_of_meromorphicOrderAt_neg h)
    obtain ⟨t,ht,le⟩ := ((H.eventually (eventually_gt_atTop B)).and
      ((hb z hz).filter_mono nhdsWithin_le_nhds)).exists
    exact (not_lt.mpr le) ht
  have e (z : ℂ) (hz : z ∈ closedBall (0:ℂ) r) (ne : g z ≠ 0) : u z = f z / g z := by
    unfold u
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt m hz,
      toMeromorphicNFAt_eq_self.mpr (((hf z hz).div (hg z hz) ne).meromorphicNFAt)]
    rfl
  have c := a.differentiableOn.circleIntegral_sub_inv_smul (mem_ball_self hr)
  simp only [sub_zero, smul_eq_mul] at c
  rw [circleIntegral.integral_congr hr.le (g := fun z => z⁻¹ * u z)
    (fun z hz => by rw [← e z (sphere_subset_closedBall hz) (hs z hz)]), c,
    inv_mul_cancel_left₀ two_pi_I_ne_zero, e 0 (mem_closedBall_self hr.le) h0]

end Matheron.Liu
