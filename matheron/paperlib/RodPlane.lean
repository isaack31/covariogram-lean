import RodTransform
import EndpointResidues
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A zero on the line normal to the second rod belongs to only
one factor. That factor vanishes on the whole complex affine plane
of the period, including the transverse real translates. -/
open Set Filter MeasureTheory Matheron.Contact Matheron.Liu
open scoped Pointwise Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Boundary.Endpoint
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "W" => (X →L[ℝ] ℂ)
variable {a b : X} {w : W} {A B : W → ℂ}

theorem uniform_one (z : w a = 0) : uniform a w = 1 := by
  unfold uniform
  simp_rw [map_smul,z,smul_zero]
  norm_num [Complex.real_smul,Real.volume_real_Icc_of_le]

theorem uniform_period (a : X) (w : W) :
    w (a+a) * Complex.exp (w a) * uniform a w = Complex.exp (w (a+a)) - 1 := by
  by_cases nz : w a = 0
  · simp [nz]
  have e (x : ℝ) : w (x • a) = w a * x := by rw [map_smul,Complex.real_smul,mul_comm]
  unfold uniform
  simp_rw [e]
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num :
    (-1:ℝ) ≤ 1),integral_exp_mul_complex nz,Complex.ofReal_neg,Complex.ofReal_one,
    mul_one,mul_neg_one,map_add,Complex.exp_add,Complex.exp_neg]
  field_simp
  ring

/-- Differentiating the exponential identity rules out a common zero. -/
private theorem simple (body : Body (rod a + rod b)) (aa : AnalyticOnNhd ℂ A univ)
    (ab : AnalyticOnNhd ℂ B univ)
    (prod : ∀ v, exponentialTransform (rod a + rod b) v = A v * B v)
    (axis : w b = 0) (hit : A w = 0) :
    w (a+a) ≠ 0 ∧ Complex.exp (w (a+a)) = 1 ∧ B w ≠ 0 := by
  let p : ℂ := volume.real (rod a + rod b)
  have np : p ≠ 0 := Complex.ofReal_ne_zero.mpr (vol_pos body).ne'
  have eq (z : ℂ) : A (z • w) * B (z • w) = uniform a (z • w) * p := by
    have e : (z • w) b = 0 := by simp [axis]
    rw [← prod]
    change Fibre.laplace _ _ = _
    rw [rod_transform body,uniform_one e,mul_one]
  have u := eq 1
  rw [one_smul,hit,zero_mul] at u
  have zero := (mul_eq_zero.mp u.symm).resolve_right np
  have per := uniform_period a w
  rw [zero,mul_zero] at per
  have period := sub_eq_zero.mp per.symm
  have nz : w (a+a) ≠ 0 := by
    rw [map_add,← two_mul]
    exact mul_ne_zero (by norm_num) (fun h => one_ne_zero ((uniform_one h).symm.trans zero))
  refine ⟨nz,period,?_⟩
  intro both
  let L (z : ℂ) := A (z • w)
  let M (z : ℂ) := B (z • w)
  have hl : DifferentiableAt ℂ L 1 :=
    (aa _ (mem_univ _)).differentiableAt.comp 1 (along w).differentiableAt
  have hm : DifferentiableAt ℂ M 1 :=
    (ab _ (mem_univ _)).differentiableAt.comp 1 (along w).differentiableAt
  have dz : HasDerivAt (fun z => L z * M z) 0 1 := by
    have l : L 1 = 0 := by simpa [L] using hit
    have m : M 1 = 0 := by simpa [M] using both
    simpa only [l,m,mul_zero,zero_mul,add_zero] using! hl.hasDerivAt.mul hm.hasDerivAt
  let C (z : ℂ) := z * w (a+a) * Complex.exp (z * w a)
  have hc : DifferentiableAt ℂ C 1 := by unfold C; fun_prop
  have h : HasDerivAt (fun z => C z * (L z * M z)) 0 1 := by
    have m : L 1 = 0 := by simpa [L] using hit
    simpa only [m,zero_mul,mul_zero,add_zero] using! hc.hasDerivAt.mul dz
  have identity : (fun z => C z * (L z * M z)) =
      (fun z => (Complex.exp (z * w (a+a)) - 1) * p) := by
    funext z
    unfold C L M
    rw [eq,← mul_assoc]
    exact congrArg (· * p) (uniform_period a (z • w))
  rw [identity] at h
  have den := (((hasDerivAt_id' (1:ℂ)).mul_const (w (a+a))).cexp.sub_const 1).mul_const p
  have contra := h.unique den
  simp only [one_mul,period] at contra
  exact (mul_ne_zero nz np) contra.symm

/-- Propagate the zero in the named factor, keeping the imaginary
part fixed. The other factor need only be nonzero at the initial point. -/
theorem period_plane (body : Body (rod a + rod b)) (aa : AnalyticOnNhd ℂ A univ)
    (ab : AnalyticOnNhd ℂ B univ)
    (prod : ∀ v, exponentialTransform (rod a + rod b) v = A v * B v)
    (axis : w b = 0) (hit : A w = 0) :
    w (a+a) ≠ 0 ∧ Complex.exp (w (a+a)) = 1 ∧ ∀ v : W, v a = w a → A v = 0 := by
  obtain ⟨nz,period,nb⟩ := simple body aa ab prod axis hit
  refine ⟨nz,period,fun v eq => ?_⟩
  let f (z : ℂ) := w + z • (v-w)
  have an : AnalyticOnNhd ℂ f univ := analyticOnNhd_const.add ((along (v-w)).analyticOnNhd _)
  have af := aa.comp an (mapsTo_univ _ _)
  have bf := ab.comp an (mapsTo_univ _ _)
  have e0 : f 0 = w := by ext1 x; simp [f]
  have init : B (f 0) ≠ 0 := by rw [e0]; exact nb
  have near : A ∘ f =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [(bf 0 (mem_univ _)).continuousAt.eventually_ne init] with z h
    have fix : f z a = w a := by simp [f,eq]
    have same : f z (a+a) = w (a+a) := by rw [map_add,fix,map_add]
    have u := uniform_period a (f z)
    rw [same,period,sub_self] at u
    have kill := (mul_eq_zero.mp u).resolve_left (mul_ne_zero nz (Complex.exp_ne_zero _))
    apply (mul_eq_zero.mp (show A (f z) * B (f z) = 0 from ?_)).resolve_right h
    rw [← prod]
    change Fibre.laplace _ _ = 0
    rw [rod_transform body,kill,zero_mul]
  have e := af.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ
    (mem_univ 0) near (mem_univ 1)
  simpa [Function.comp_def,f] using e

end Matheron.Boundary.Endpoint
