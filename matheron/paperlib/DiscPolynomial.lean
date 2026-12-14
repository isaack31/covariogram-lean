import FiniteTraces

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate BigOperators
noncomputable section
namespace Matheron.Liu

open Polynomial

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}
local notation "V" => E →L[ℝ] ℂ

theorem ray_analytic_joint (hK : Body K) (p : V × ℂ) :
    AnalyticAt ℂ (fun q : V × ℂ => ray K q.1 q.2) p := by
  have a : AnalyticAt ℂ (fun q : V × ℂ => q.2 • q.1) p :=
    analyticAt_snd.smul analyticAt_fst
  exact analyticAt_const.mul ((transform_entire hK _ (mem_univ _)).comp a)

theorem ray_clear_radius (hK : Body K) (v : V) (R : ℝ) :
    ∃ r : ℝ, R < r ∧ ∀ z ∈ sphere (0:ℂ) r, ray K v z ≠ 0 := by
  have h : AnalyticOnNhd ℂ (ray K v) univ :=
    fun z _ => (ray_valid hK v).entire.analyticAt z
  have co := h.preimage_zero_mem_codiscrete (x := 0) (by rw [ray_zero hK]; norm_num)
  have f := (isCompact_closedBall (0:ℂ) (R+1)).finite_sdiff_of_mem_codiscreteWithin
    (codiscreteWithin_mono (subset_univ _) co)
  obtain ⟨r,⟨l,u⟩,e⟩ := (Set.Ioo_infinite (show R < R+1 by linarith)).exists_notMem_finite
    (f.image (fun z => ‖z‖))
  refine ⟨r,l,fun z hz h0 => ?_⟩
  have eq := mem_sphere_zero_iff_norm.mp hz
  exact e ⟨z,⟨mem_closedBall_zero_iff.mpr (eq.trans_le u.le),by simp [h0]⟩,eq⟩

/-- One polynomial describes every zero in the prescribed disk, counted
with analytic order. A larger zero-free boundary works on a neighbourhood. -/
theorem ray_polynomial (hK : Body K) (x : V) (R : ℝ) :
    ∃ (m : ℕ) (P : V → ℂ[X]), PolyAt P x m ∧
      ∀ᶠ y in 𝓝 x, ∀ a : ℂ, ‖a‖ ≤ R → (P y).roots.count a = mult (ray K y) a := by
  obtain ⟨r,lt,hs⟩ := ray_clear_radius hK x R
  let f := fun p : V × ℂ => ray K p.1 p.2
  have near : ∀ᶠ y in 𝓝 x, ∀ z ∈ sphere (0:ℂ) r, f (y,z) ≠ 0 :=
    tube_eventually (p := fun p => f p ≠ 0) (isCompact_sphere _ _)
      (fun z hz => (ray_analytic_joint hK (x,z)).continuousAt.eventually_ne (hs z hz))
  let Z := fun y => AnalyticOnNhd.zeroMultiset (ray K y) (ball (0:ℂ) r)
  have a : FiniteTraces Z x := by
    let : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ _
    intro k
    exact (TauCeti.Contour.differentiableOn_sum_map_pow_zeroMultiset (f := f)
      (U := {y | ∀ z ∈ sphere (0:ℂ) r, f (y,z) ≠ 0})
      (fun _ _ _ _ => ray_analytic_joint hK _) (fun _ hy => hy) k).analyticAt_of_finiteDimensional near
  obtain ⟨m,P,p,ez⟩ := a.polynomial
  refine ⟨m,P,p,?_⟩
  filter_upwards [near,ez] with y hy ey z hz
  have g : AnalyticOnNhd ℂ (ray K y) (closedBall 0 r) :=
    fun t _ => (ray_valid hK y).entire.analyticAt t
  rw [ey, (ray_valid hK y).mult_eq, g.analyticOrderAt_eq_count_zeroMultiset hy
    (mem_closedBall_zero_iff.mpr (hz.trans lt.le)), ENat.toNat_natCast]

end Matheron.Liu
