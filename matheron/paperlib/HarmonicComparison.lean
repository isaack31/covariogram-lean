import RegularMoments
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import Mathlib.Analysis.Complex.Harmonic.Analytic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate BigOperators
noncomputable section
namespace Matheron.Liu

open InnerProductSpace

/-- A continuous trace over the zeros in a closed disc is subharmonic
if at each point it admits a lower harmonic support from the strict interior. -/
theorem subharmonic_of_support {u : ℂ → ℝ} (hc : Continuous u)
    (hs : ∀ x, ∃ h : ℂ → ℝ, HarmonicAt h x ∧ u x = h x ∧
      ∀ᶠ y in 𝓝 x, h y ≤ u y) (s : Set ℂ) : SubharmonicOn u s := by
  refine ⟨hc.continuousOn, fun x _ => ?_⟩
  obtain ⟨h,hh,eq,le⟩ := hs x
  obtain ⟨U,hu,ho,hx⟩ := _root_.mem_nhds_iff.mp (hh.eventually.and le)
  have H : HarmonicOnNhd h U := fun _ hy => (hu hy).1
  exact H.subharmonicOn.frequently_le_setAverage_of_le ho hc.continuousOn
    (fun _ hy => (hu hy).2) hx eq

def SubApprox (f : ℂ → ℝ) : Prop :=
  ∃ u : ℕ → ℂ → ℝ, (∀ n, Continuous (u n)) ∧ (∀ n s, SubharmonicOn (u n) s) ∧
    ∀ c : ℂ, TendstoUniformlyOn u f atTop (closedBall c 1)

theorem SubApprox.compare {f H : ℂ → ℝ} {c : ℂ} (ha : SubApprox f)
    (hh : HarmonicOnNhd H (ball c 1)) (hc : ContinuousOn H (closedBall c 1))
    (he : EqOn H f (sphere c 1)) : ∀ x ∈ closedBall c 1, f x ≤ H x := by
  obtain ⟨u,cu,su,tu⟩ := ha
  intro x hx
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp (tu c) (ε/2) (by positivity)).exists
  have cmp := (su n (ball c 1)).le_of_le_sphere (cu n).continuousOn
    (hh.add (harmonicOnNhd_const (ε/2))) (hc.add continuousOn_const)
  have bd : ∀ y ∈ sphere c 1, u n y ≤ H y + ε/2 := by
    intro y hy
    rw [he hy]
    have h := hn y (sphere_subset_closedBall hy)
    rw [Real.dist_eq, abs_lt] at h
    linarith
  have l := cmp bd x hx
  rw [Pi.add_apply] at l
  have h := hn x hx
  rw [Real.dist_eq, abs_lt] at h
  linarith

theorem harmonic_of_subApprox {f : ℂ → ℝ} (hp : SubApprox f) (hn : SubApprox (-f))
    (c : ℂ) : HarmonicAt f c := by
  have C : ContinuousOn f (closedBall c 1) := by
    obtain ⟨u,cu,_,tu⟩ := hp
    exact (tu c).continuousOn (Eventually.frequently (Eventually.of_forall
      fun n => (cu n).continuousOn))
  obtain ⟨H,hh,hc,he⟩ := exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
    (C.mono sphere_subset_closedBall)
  have eq : H =ᶠ[𝓝 c] f := by
    filter_upwards [closedBall_mem_nhds c zero_lt_one] with x hx
    exact le_antisymm (neg_le_neg_iff.mp (hn.compare hh.neg hc.neg
      (fun y hy => congrArg Neg.neg (he hy)) x hx)) (hp.compare hh hc he x hx)
  exact (harmonicAt_congr_nhds eq).mp (hh c (mem_ball_self zero_lt_one))

end Matheron.Liu
