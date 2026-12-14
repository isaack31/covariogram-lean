import TransformCoordinates
import FibreAlternative

open Set MeasureTheory Filter
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Fibre

variable {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private def form (f : X →L[ℝ] ℂ) (t : ℂ) : X × ℝ →L[ℝ] ℂ :=
  f.coprod (t • Complex.ofRealCLM)

private theorem pair_form [MeasureSpace X] (A : Set (X × ℝ)) (f : X →L[ℝ] ℂ) (t : ℂ) :
    pair A (form f t) = spectrum A f t := by
  have eq : -(form f t) = form (-f) (-t) := by
    apply ContinuousLinearMap.ext
    intro x
    change -(f x.1 + t * (x.2:ℂ)) = -f x.1 + (-t) * x.2
    rw [neg_add,neg_mul]
  rw [pair,eq]
  rfl

private theorem all_forms (v : (X × Y) × ℝ →L[ℝ] ℂ) :
    ∃ (f : X →L[ℝ] ℂ) (g : Y →L[ℝ] ℂ) (t : ℂ), v = form (f.coprod g) t := by
  let w := v.comp (ContinuousLinearMap.inl ℝ (X × Y) ℝ)
  let r := v.comp (ContinuousLinearMap.inr ℝ (X × Y) ℝ)
  refine ⟨w.comp (ContinuousLinearMap.inl ℝ X Y),
    w.comp (ContinuousLinearMap.inr ℝ X Y),r 1,?_⟩
  have idr : r 1 • Complex.ofRealCLM = r := by
    apply ContinuousLinearMap.ext
    intro z
    change r 1 * (z:ℂ) = r z
    rw [mul_comm,← Complex.real_smul,← map_smul,smul_eq_mul,mul_one]
  rw [form,ContinuousLinearMap.coprod_comp_inl_inr,idr]
  exact (ContinuousLinearMap.coprod_comp_inl_inr v).symm

variable [MeasureSpace X] [BorelSpace X] [MeasureSpace Y] [BorelSpace Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    [(volume : Measure X).IsAddHaarMeasure] [(volume : Measure Y).IsAddHaarMeasure]
    {A : Set (X × ℝ)} {B : Set (Y × ℝ)}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}

/-- Full covariogram equality in the original coordinates is equivalent to
the transform condition in shared-line coordinates. -/
theorem match_iff (hK : Body K) (hL : Body L)
    {e : E ≃ₗ[ℝ] ((X × Y) × ℝ)} {s t : (X × Y) × ℝ}
    (k : (fun x => e x - s) '' K = fuse A B)
    (l : (fun x => e x - t) '' L = fuse A (-B)) :
    Match A B ↔ covariogram K = covariogram L := by
  let : (volume : Measure (X × Y)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : (volume : Measure ((X × Y) × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  rw [affine_iff hK hL e s t,k,l]
  constructor
  · intro h v
    obtain ⟨f,g,z,rfl⟩ := all_forms v
    rw [pair_form,pair_form]
    exact h f g z
  · intro h f g z
    rw [← pair_form,← pair_form]
    exact h _

end Matheron.Fibre
