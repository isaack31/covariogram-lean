import TransformConverse

open MeasureTheory Set MeasureTheory.Measure
open scoped NNReal
noncomputable section
namespace Matheron.Fibre

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasureSpace F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure]

def laplace (C : Set F) (v : F →L[ℝ] ℂ) := ∫ y in C, Complex.exp (v y)

def pair (C : Set F) (v : F →L[ℝ] ℂ) := laplace C v * laplace C (-v)

theorem translate_laplace {C : Set F} (h : IsCompact C) (v : F →L[ℝ] ℂ) (s : F) :
    laplace ((fun y => y - s) '' C) v = Complex.exp (-(v s)) * laplace C v := by
  let f := fun y => y - s
  have pres : MeasurePreserving f := measurePreserving_sub_right volume s
  have hc : Continuous f := continuous_id.sub continuous_const
  have hi : Function.Injective f := fun x y e => sub_left_inj.mp e
  have e := setIntegral_map (μ := volume) (g := f) (h.image hc).measurableSet
    (f := fun y => Complex.exp (v y)) (v.continuous.cexp.aestronglyMeasurable)
    pres.measurable.aemeasurable
  rw [pres.map_eq,Set.preimage_image_eq _ hi] at e
  rw [laplace,e,laplace,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [show f y = y - s from rfl,map_sub,sub_eq_add_neg,add_comm,Complex.exp_add]

private theorem pair_shift {C : Set F} (h : IsCompact C) (v : F →L[ℝ] ℂ) (s : F) :
    pair ((fun y => y - s) '' C) v = pair C v := by
  rw [pair,translate_laplace h,translate_laplace h,mul_mul_mul_comm,← Complex.exp_add,_root_.neg_apply,
    neg_neg,neg_add_cancel,Complex.exp_zero,one_mul,pair]

variable [FiniteDimensional ℝ F]

theorem linear_laplace_pos (e : E ≃L[ℝ] F) :
    ∃ c : ℝ, 0 < c ∧ ∀ {P : Set E}, IsCompact P → ∀ u : F →L[ℝ] ℂ,
      exponentialTransform P (u.comp e.toContinuousLinearMap) = (c:ℂ) * laplace (e '' P) u := by
  let μ := (volume : Measure E).map e
  let : μ.IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  let a := μ.addHaarScalarFactor volume
  have hp : (0 : ℝ≥0) < a := addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  refine ⟨a,hp,?_⟩
  intro P k u
  have hc := k.image e.continuous
  have H := setIntegral_map (μ := volume) (g := e) hc.measurableSet
    (f := fun y => Complex.exp (u y)) (u.continuous.cexp.aestronglyMeasurable)
    e.continuous.measurable.aemeasurable
  rw [Set.preimage_image_eq _ e.injective,
    show (volume : Measure E).map e = a • (volume : Measure F) from
      isAddLeftInvariant_eq_smul μ volume,
    Measure.restrict_smul,integral_smul_nnreal_measure,NNReal.smul_def,Complex.real_smul] at H
  exact H.symm

theorem linear_laplace (e : E ≃L[ℝ] F) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ {P : Set E}, IsCompact P → ∀ u : F →L[ℝ] ℂ,
      exponentialTransform P (u.comp e.toContinuousLinearMap) = c * laplace (e '' P) u := by
  obtain ⟨c,pos,eq⟩ := linear_laplace_pos e
  exact ⟨c,by exact_mod_cast pos.ne',eq⟩

private theorem affine_pair (e : E ≃L[ℝ] F) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ {P : Set E}, Body P → ∀ (s : F) (v : F →L[ℝ] ℂ),
      exponentialTransform P (v.comp e.toContinuousLinearMap) *
        exponentialTransform P (-(v.comp e.toContinuousLinearMap)) =
          c * pair ((fun x => e x - s) '' P) v := by
  obtain ⟨a,hn,I⟩ := linear_laplace e
  refine ⟨a*a,mul_ne_zero hn hn,?_⟩
  intro P hP s v
  have hc := hP.compact.image e.continuous
  have eq : (fun x => e x - s) '' P = (fun y => y - s) '' (e '' P) := by
    rw [image_image]
  rw [eq,pair_shift hc,pair,← mul_mul_mul_comm,I hP.compact v,
    show -(v.comp e.toContinuousLinearMap) = (-v).comp e.toContinuousLinearMap from rfl,I hP.compact]

/-- A common linear chart with independent translations preserves the
covariogram comparison. The target carries any chosen Haar measure. -/
theorem affine_iff (hK : Body K) (hL : Body L) (e : E ≃ₗ[ℝ] F) (s t : F) :
    covariogram K = covariogram L ↔
      ∀ v, pair ((fun x => e x - s) '' K) v = pair ((fun x => e x - t) '' L) v := by
  rw [covariogram_iff_exponential_product hK hL]
  let d := e.toContinuousLinearEquiv
  obtain ⟨c,hc,H⟩ := affine_pair d
  constructor
  · intro h v
    exact mul_left_cancel₀ hc (((H hK s v).symm.trans (h _)).trans (H hL t v))
  · intro h u
    let v := u.comp d.symm.toContinuousLinearMap
    have eq : v.comp d.toContinuousLinearMap = u := by
      apply ContinuousLinearMap.ext
      intro x
      simp [v]
    have w := ((H hK s v).trans (congrArg (c * ·) (h v))).trans (H hL t v).symm
    rw [eq] at w
    exact w

end Matheron.Fibre
