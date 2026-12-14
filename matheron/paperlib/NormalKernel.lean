import DepthLaw

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal Pointwise
noncomputable section
namespace Matheron.Surface
open Tails
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "S" => sphere (0 : V) 1
local notation "P" => V × ℝ
variable {K : Set (EuclideanSpace ℝ (Fin n))}


variable {hK : Body K}
namespace BoundaryFrame
variable (B : BoundaryFrame hK)

variable {D : C(EuclideanSpace ℝ (Fin n),EuclideanSpace ℝ (Fin n))}

def normalKernel (D : C(V,V)) (b : Cutoff) (ψ : C(V,ℝ)) (t : ℝ) (z : S × ℝ) :=
  ψ (B.dir z.1) * depthKernel (fun r => b r * ⟪D (t • (r • B.dir z.1)),B.dir z.1⟫) z.2

theorem normalKernel_meas (D : C(V,V)) (b : Cutoff) (ψ : C(V,ℝ)) (t : ℝ) :
    Measurable (B.normalKernel D b ψ t) := by
  let f := fun z : P => fun r : ℝ =>
    b r * ⟪D (t • (r • z.1)),z.1⟫ * (r * Real.exp (-r*z.2))
  have cb : Continuous (fun r : ℝ => b r) := b.continuous
  have c : Continuous (fun z => ∫ r in (0:ℝ)..1, f z r) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := f) (by unfold f Function.uncurry; fun_prop) 0 1
  have mc := c.measurable.comp B.projection_meas
  have mp : Measurable (fun z : S × ℝ => ψ (B.dir z.1)) :=
    ψ.continuous.measurable.comp (B.measurable_dir.comp measurable_fst)
  unfold normalKernel depthKernel
  simpa only [f,Function.comp_def,projection,Pi.mul_def] using mp.mul mc

theorem normalKernel_bound {L : Set (EuclideanSpace ℝ (Fin n))}
    (hL : Body L) (range : ∀ x, D x ∈ L) (b : Cutoff) (ψ : C(V,ℝ)) :
    ∃ G : S × ℝ → ℝ, Integrable G B.depths ∧ ∀ t z, ‖B.normalKernel D b ψ t z‖ ≤ G z := by
  obtain ⟨R,bd⟩ := hL.compact.isBounded.exists_norm_le
  obtain ⟨M,mp⟩ := (isCompact_sphere (0:V) 1).exists_bound_of_continuousOn ψ.continuous.continuousOn
  obtain ⟨_,_,_,int⟩ := depth_regular b
  refine ⟨fun z => |M| * (|R| * depthKernel b z.2),
    ((int.comp_snd B.law).const_mul _).const_mul _, fun t z => ?_⟩
  let u := B.dir z.1
  rw [normalKernel,norm_mul]
  refine mul_le_mul ((mp _ (B.normal z.1).property).trans (le_abs_self _)) ?_
    (norm_nonneg _) (abs_nonneg _)
  let f := fun r : ℝ => b r * ⟪D (t • (r • u)),u⟫ * (r * Real.exp (-r*z.2))
  have cb : Continuous (fun r : ℝ => b r) := b.continuous
  change ‖∫ r in (0:ℝ)..1, f r‖ ≤ |R| * ∫ r in (0:ℝ)..1, b r * (r * Real.exp (-r*z.2))
  rw [← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  apply intervalIntegral.integral_mono_on zero_le_one
    ((show Continuous f by unfold f; fun_prop).norm.intervalIntegrable _ _)
    ((show Continuous (fun r : ℝ => |R| * (b r * (r * Real.exp (-r*z.2)))) by
      fun_prop).intervalIntegrable _ _)
  intro r hr
  have e : |⟪D (t • (r • u)),u⟫| ≤ |R| := by
    have est := abs_real_inner_le_norm (D (t • (r • u))) u
    rw [show ‖u‖ = 1 from B.dir_unit _,mul_one] at est
    exact est.trans ((bd _ (range _)).trans (le_abs_self _))
  simp only [f,Real.norm_eq_abs,abs_mul,abs_of_nonneg b.nonneg,
    abs_of_nonneg hr.1,abs_of_pos (Real.exp_pos _)]
  rw [mul_left_comm |R|, ← mul_assoc (b r) |R|]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e b.nonneg)
    (mul_nonneg hr.1 (Real.exp_pos _).le)

theorem normalKernel_integral (D : C(V,V)) (b : Cutoff) (ψ : C(V,ℝ)) (t : ℝ)
    (i : Integrable (B.normalKernel D b ψ t) B.depths) :
    (∫ z, B.normalKernel D b ψ t z ∂B.depths) =
      areaTest (surface (body hK)) (ψ * radialMean D b t) := by
  rw [depths,integral_prod _ i,areaTest_surface,← B.image,
    integral_map (f := fun u : S => (ψ * radialMean D b t) u.val) B.meas.aemeasurable
      (((ψ * radialMean D b t).continuous.comp continuous_subtype_val).aestronglyMeasurable)]
  apply integral_congr_ae
  filter_upwards with u
  simp only [normalKernel,integral_const_mul,depth_radial,ContinuousMap.mul_apply,dir]

end BoundaryFrame

end Matheron.Surface
