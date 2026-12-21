import PolygonChord
import SupportPlane
import TransformCoordinates

/-! A common Laplace zero selects a real cosine on a normalized
axis. Translations affect its phase but leave the selected zero intact. -/
open Set MeasureTheory Matheron.DoubleTilt Matheron.Liu Matheron.Boundary
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.Profile
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "P" => ℝ × ℝ
local instance : (volume : Measure P).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
variable {C : Set P} {T : Set W} {S : Set X} {z : ℂ}

def wave (z : ℂ) : P →L[ℝ] ℂ :=
  z • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))

theorem image_zero (e : W ≃L[ℝ] P) (v : W) (kt : IsCompact T)
    (chart : (fun y => e (y+v)) '' T = C)
    (zero : (∫ y in T, Complex.exp (z * (e y).1)) = 0) : Fibre.laplace C (wave z) = 0 := by
  obtain ⟨d,nd,tr⟩ := Fibre.linear_laplace e
  have vanish : Fibre.laplace (e '' T) (wave z) = 0 :=
    (mul_eq_zero.mp ((tr kt (wave z)).symm.trans zero)).resolve_left nd
  have eq : C = (fun y => y - (-e v)) '' (e '' T) := by
    rw [← chart,image_image]
    simp only [sub_neg_eq_add,map_add]
  rw [eq,Fibre.translate_laplace (kt.image e.continuous),vanish,mul_zero]

theorem real_frequency (body : Body S) (sym : -S = S) (e : X ≃L[ℝ] P) (u : X)
    (first : ∀ x, (e x).1 = ⟪u,x⟫) (unit : supportValue S 0 u = 1)
    (zero : Fibre.laplace (e '' S) (wave z) = 0) :
    ∃ r > (0:ℝ), moment (e '' S) r = 0 ∧
      ∀ a : ℝ, (Complex.exp (z * a)).re = Real.cos (r*a) := by
  obtain ⟨_,_,chord⟩ := chord_zeros body sym
  obtain ⟨d,_,tr⟩ := Fibre.linear_laplace e
  let c : ℂ := Real.pi * Complex.I
  let q := z/c
  have nc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  have eval : q • fourierAxis u = (wave z).comp e.toContinuousLinearMap := by
    rw [fourierAxis,smul_smul,show q*c = z from div_mul_cancel₀ _ nc]
    ext1 x
    change z * (⟪u,x⟫ : ℂ) = z * ((e x).1 : ℂ)
    rw [first]
  have hit : radialValue (exponentialTransform S) u q = 0 := by
    rw [radialValue,eval,tr body.compact,zero,mul_zero]
  have nz : z ≠ 0 := by
    intro hz
    have q0 : q = 0 := by simp [q,hz]
    rw [radialValue,q0,show (0:ℂ) • fourierAxis u = 0 from zero_smul ℂ (fourierAxis u)] at hit
    simp [exponentialTransform,Complex.real_smul,(vol_pos body).ne'] at hit
  have pure := (chord u unit).1 q hit
  have re : z.re = 0 := by
    have eq : z = (q.re:ℂ) * c := by rw [pure]; exact (div_mul_cancel₀ z nc).symm
    rw [eq]
    simp [c]
  have im : z.im ≠ 0 := fun h => nz (Complex.ext re h)
  have cos (a : ℝ) : (Complex.exp (z*a)).re = Real.cos (|z.im| * a) := by
    simp only [Complex.exp_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,re,
      Complex.mul_im,zero_mul,mul_zero,sub_zero,zero_add,Real.exp_zero,one_mul]
    rcases le_total 0 z.im with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,neg_mul,Real.cos_neg]
  refine ⟨_,abs_pos.mpr im,?_,cos⟩
  have it := (wave z).continuous.cexp.continuousOn.integrableOn_compact
    (μ := volume) (body.compact.image e.continuous)
  have eq := (Complex.reCLM.integral_comp_comm it).symm
  change Complex.re (Fibre.laplace (e '' S) (wave z)) =
    ∫ y in e '' S, (Complex.exp (z*y.1)).re at eq
  rw [zero,Complex.zero_re] at eq
  unfold moment
  simpa only [cos] using eq.symm

def phase (r : ℝ) (z : ℂ) (t : ℝ) : ℂ →L[ℝ] ℝ :=
  Real.sin r • (Complex.reCLM.comp
    (Complex.exp (z * t) • ContinuousLinearMap.id ℝ ℂ))

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem phase_value {r : ℝ} (cos : ∀ a : ℝ, (Complex.exp (z * a)).re = Real.cos (r*a))
    (e : W ≃L[ℝ] P) (v x : W) :
    phase r z (e v).1 (Complex.exp (z*(e x).1)) = Real.sin r * Real.cos (r*(e (x+v)).1) := by
  change Real.sin r * (Complex.exp (z*(e v).1) * Complex.exp (z*(e x).1)).re = _
  rw [← Complex.exp_add,← mul_add,add_comm ((e v).1 : ℂ),← Complex.ofReal_add,cos,
    map_add,Prod.fst_add]

theorem phase_zero (e : W ≃L[ℝ] P) (kt : IsCompact T) (L : ℂ →L[ℝ] ℝ)
    (zero : (∫ y in T, Complex.exp (z * (e y).1)) = 0) (s : W) :
    (∫ y in T, L (Complex.exp (z * (e (y+s)).1))) = 0 := by
  let w := (wave z).comp e.toContinuousLinearMap
  have ct : Continuous (fun y => Complex.exp (w (y+s))) :=
    (w.continuous.comp (continuous_id.add continuous_const)).cexp
  change (∫ y in T, L (Complex.exp (w (y+s)))) = 0
  rw [L.integral_comp_comm (ct.continuousOn.integrableOn_compact kt)]
  have tr := shifted_integral kt w s 0
  rw [show Boundary.shifted T 0 = T by simp [Boundary.shifted]] at tr
  change (∫ y in T, Complex.exp (w y)) = 0 at zero
  rw [tr,zero,zero_mul,map_zero]

theorem uniform_test (r : ℝ) : UniformContinuous (fun z : P => Real.sin r * Real.cos (r*z.1)) := by
  have lip : LipschitzWith 1 Real.cos := LipschitzWith.of_dist_le_mul fun a b => by
    simpa [Real.dist_eq] using Real.abs_cos_sub_cos_le a b
  have h := (r • ContinuousLinearMap.fst ℝ ℝ ℝ).uniformContinuous
  exact ((Real.sin r • ContinuousLinearMap.id ℝ ℝ).uniformContinuous.comp
    (lip.uniformContinuous.comp h))

end Matheron.Profile
