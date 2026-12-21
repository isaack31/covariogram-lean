import AxisLeading
import FaceTilt

/-! If the projection of a supporting face on the second axis is a
singleton, the transverse tilt has a nonzero limit. No rate of narrowing
of the caps or volume hypothesis on the exposed fibre is needed. -/
open Set MeasureTheory Filter Matheron.Boundary
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Liu

local notation "E" => EuclideanSpace ℝ (Fin 6)
variable {K : Set E} {u v : E} {c : ℝ}

theorem trace_of_face (hK : Body K)
    (face : ∀ x ∈ K, ⟪u,x⟫ = hK.support 0 u → ⟪v,x⟫ = c) : TransverseTrace K u v := by
  rintro z ⟨decay,_⟩
  let a := Complex.exp (z*c)
  let f (x : E) := Complex.exp (z*(⟪v,x⟫:ℂ)) - a
  have cf : Continuous f := by unfold f; fun_prop
  have lim : Tendsto (tiltedMean K u (fun x => ‖f x‖)) atTop (𝓝 0) := by
    refine tilted_face_limit hK u (cf.norm.continuousOn.integrableOn_compact hK.compact)
      (fun x _ => norm_nonneg _) (fun b _ => ?_) (fun x hx e => ?_)
    · exact hK.compact.inter_right (isClosed_le continuous_const cf.norm)
    · simp [f,face x hx e,a]
  have bd (t : ℝ) : ‖tiltTrace K (axis u) (axis v) t z - a‖ ≤
      tiltedMean K u (fun x => ‖f x‖) t := by
    let w (x : E) := Real.exp ⟪t • u,x⟫
    have cw : Continuous w := Real.continuous_exp.comp (innerSL ℝ (t • u)).continuous
    have cc : Continuous (fun x => (w x:ℂ)) := Complex.continuous_ofReal.comp cw
    let ξ := z • axis v + axis (t • u)
    have num : IntegrableOn (fun x => Complex.exp (ξ x)) K :=
      (Complex.continuous_exp.comp ξ.continuous).continuousOn.integrableOn_compact hK.compact
    have den : (∫ x in K, (w x : ℂ)) = (laplace K (t • u) : ℂ) := by
      rw [integral_complex_ofReal]; rfl
    have ne := Complex.ofReal_ne_zero.mpr (hK.laplace_pos (t • u)).ne'
    have rep : tiltTrace K (axis u) (axis v) t z - a =
        (∫ x in K, (w x:ℂ) * f x) / (laplace K (t • u):ℂ) := by
      have prod (x) : (w x:ℂ) * f x = Complex.exp (ξ x) - (w x:ℂ)*a := by
        change _ = Complex.exp (z * (⟪v,x⟫:ℂ) + (⟪t • u,x⟫:ℂ)) - _
        rw [Complex.exp_add,← Complex.ofReal_exp,mul_comm (Complex.exp _)]
        exact mul_sub _ _ _
      simp_rw [prod]
      rw [tiltTrace,axis_scale,real_normalizer,exponentialTransform,integral_sub num
        ((cc.continuousOn.integrableOn_compact hK.compact).mul_const a),integral_mul_const,den]
      unfold ξ
      field_simp
    rw [rep,norm_div,Complex.norm_real,Real.norm_of_nonneg (hK.laplace_pos _).le]
    apply div_le_div_of_nonneg_right _ (hK.laplace_pos _).le
    apply (norm_integral_le_integral_norm _).trans_eq
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change ‖(w x:ℂ) * f x‖ = w x * ‖f x‖
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ w x from (Real.exp_pos _).le)]
  have h := le_of_tendsto_of_tendsto (decay.sub_const a).norm lim (Eventually.of_forall bd)
  rw [zero_sub,norm_neg] at h
  exact (norm_pos_iff.mpr (Complex.exp_ne_zero (z*c))).not_ge h

end Matheron.Liu
