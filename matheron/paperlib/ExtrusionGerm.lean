import ContactLaplace
import FibreEntire
import TransformCoordinates

/-! Continuation of the real cross identity and transfer to an extrusion.
The two changes of Haar measure are common to both transforms. -/
open Set Filter MeasureTheory Matheron.Liu Matheron.Fibre
open scoped Pointwise Topology
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "D" => (X × X)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "T" => (E₃ × ℝ)
local notation "V" => (E₄ →L[ℝ] ℂ)
variable {A B : Set D}

def RealCross (A B : Set D) : Prop :=
  ∀ᶠ w in 𝓝 (0 : D →L[ℝ] ℝ),
    Fibre.laplace A (Complex.ofRealCLM.comp w) * Fibre.laplace B (Complex.ofRealCLM.comp (-w)) =
    Fibre.laplace A (Complex.ofRealCLM.comp (-w)) * Fibre.laplace B (Complex.ofRealCLM.comp w)

private theorem entire_cross {K L : Set E₄} (k : IsCompact K) (l : IsCompact L)
    (e : E₄ ≃L[ℝ] D) (germ : RealCross (e '' K) (e '' L)) (v : V) :
    exponentialTransform K v * exponentialTransform L (-v) =
      exponentialTransform K (-v) * exponentialTransform L v := by
  let : (volume : Measure D).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨c,_,ch⟩ := Fibre.linear_laplace e
  have a : AnalyticOnNhd ℂ (exponentialTransform K) univ :=
    transform_image_entire k (a := id) continuous_id
  have b : AnalyticOnNhd ℂ (exponentialTransform L) univ :=
    transform_image_entire l (a := id) continuous_id
  let F (z : V) := exponentialTransform K z * exponentialTransform L (-z)
  let G (z : V) := exponentialTransform K (-z) * exponentialTransform L z
  have f : AnalyticOnNhd ℂ F univ := fun z _ =>
    (a z trivial).mul ((b (-z) trivial).comp (show AnalyticAt ℂ (fun u : V => -u) z from analyticAt_id.neg))
  have g : AnalyticOnNhd ℂ G univ := fun z _ =>
    ((a (-z) trivial).comp (show AnalyticAt ℂ (fun u : V => -u) z from analyticAt_id.neg)).mul (b z trivial)
  let W (z : V) := (Complex.reCLM.comp z).comp e.symm.toContinuousLinearMap
  have lim : Tendsto W (𝓝 0) (𝓝 0) := by
    have cont : Continuous W := by unfold W; fun_prop
    simpa [W] using cont.tendsto 0
  have near : ∀ᶠ z in 𝓝 (0:V), F z - G z = 0 := by
    apply real_slice_identity (by ext1 x; simp [bar_apply])
      ((f 0 (mem_univ _)).sub (g 0 (mem_univ _)))
    filter_upwards [lim.eventually germ] with z h real
    have eq : (Complex.ofRealCLM.comp (W z)).comp e.toContinuousLinearMap = z := by
      ext1 x
      change ((z (e.symm (e x))).re : ℂ) = z x
      rw [e.symm_apply_apply,real_form real]
    have neg : (Complex.ofRealCLM.comp (-W z)).comp e.toContinuousLinearMap = -z := by
      calc
        _ = -((Complex.ofRealCLM.comp (W z)).comp e.toContinuousLinearMap) := by ext1 x; simp
        _ = _ := congrArg Neg.neg eq
    have ch' {P : Set E₄} (kp : IsCompact P) := ch kp (Complex.ofRealCLM.comp (W z))
    have ch'' {P : Set E₄} (kp : IsCompact P) := ch kp (Complex.ofRealCLM.comp (-W z))
    simp only [eq] at ch'
    simp only [neg] at ch''
    change F z - G z = 0
    unfold F G
    rw [ch' k,ch'' l,ch'' k,ch' l,mul_mul_mul_comm,mul_mul_mul_comm c _ c,h,sub_self]
  exact f.eqOn_of_preconnected_of_eventuallyEq g isPreconnected_univ
    (mem_univ 0) (near.mono fun _ h => sub_eq_zero.mp h) (mem_univ v)

/-- Put the segment on the last coordinate. Only a real germ at zero
is needed for the determinant at every complex frequency. -/
theorem RealCross.extrusion (germ : RealCross A B) (k : IsCompact A) (l : IsCompact B)
    (φ : D ≃L[ℝ] T) (eq : φ '' B = grow (φ '' A)) :
    ∀ f t, det (φ '' A) f t = 0 := by
  let : (volume : Measure T).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let e₀ : E₄ ≃ₗ[ℝ] D := LinearEquiv.ofFinrankEq _ _ (by simp [Module.finrank_prod])
  let e := e₀.toContinuousLinearEquiv
  let u := e.trans φ
  have ea : e '' (e.symm '' A) = A := e.image_symm_image _
  have eb : e '' (e.symm '' B) = B := e.image_symm_image _
  have ca : u '' (e.symm '' A) = φ '' A := by rw [← ea]; simp [u,image_image]
  have cb : u '' (e.symm '' B) = φ '' B := by rw [← eb]; simp [u,image_image]
  have ka := k.image e.symm.continuous
  have kb := l.image e.symm.continuous
  obtain ⟨c,nz,ch⟩ := Fibre.linear_laplace u
  intro f t
  let w := f.coprod (t • Complex.ofRealCLM)
  have h := entire_cross ka kb e (by rwa [ea,eb]) (w.comp u.toContinuousLinearMap)
  have neg : -(w.comp u.toContinuousLinearMap) = (-w).comp u.toContinuousLinearMap := by rfl
  rw [neg,ch ka,ch kb,ch ka,ch kb,ca,cb,mul_mul_mul_comm,mul_mul_mul_comm c _ c] at h
  have zz (P : Set T) : Fibre.laplace P (-w) = Z P (-f) (-t) := by
    unfold Fibre.laplace Z
    apply integral_congr_ae
    filter_upwards with x
    change Complex.exp (-(f x.1 + t * (x.2:ℂ))) = Complex.exp (-(f x.1) + -t * (x.2:ℂ))
    rw [neg_add,neg_mul]
  have cross := mul_left_cancel₀ (mul_ne_zero nz nz) h
  rw [zz,zz] at cross
  rw [det,← eq,sub_eq_zero,mul_comm (Z (φ '' B) f t)]
  exact cross.symm

end Matheron.DoubleTilt
