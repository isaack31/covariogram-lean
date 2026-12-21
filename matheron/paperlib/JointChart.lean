import JointIntegral
import TransformCoordinates

/-! Restore the ambient transform. The Jacobian of the coordinate
map and the two translations enter separated positive factors. -/
open Set MeasureTheory
open scoped RealInnerProductSpace Pointwise Topology
noncomputable section
namespace Matheron.Boundary
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
variable {I J : Set (X₂ × Y)} {y : X₂} {v u : X₂}

local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "T" => ((X₂ × X₂) × Y)
variable {K : Set E} {i j : V}

theorem joint_transform (hK : Body K) (k : IsCompact I) (l : IsCompact J)
    (bi : Body (Prod.fst '' I)) (bj : Body (Prod.fst '' J))
    (φ : E ≃L[ℝ] T) (r : T)
    (chart : jointBody I J = (fun z => z-r) '' (φ '' K))
    (pj : ∀ z, j z = (⟪u,(φ z).1.1⟫:ℂ)) (pi : ∀ z, i z = (⟪v,(φ z).1.2⟫:ℂ)) :
    ∃ d e : ℝ → ℝ, (∀ s, 0 < d s) ∧ (∀ t, 0 < e t) ∧
      ∀ s t : ℝ, exponentialTransform K ((s:ℂ) • j + (t:ℂ) • i) =
        ↑(d s * e t * jointArea I J u v s t) := by
  let : (volume : Measure (X₂ × X₂)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : (volume : Measure T).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨c,pc,changeVar⟩ := Fibre.linear_laplace_pos φ
  refine ⟨fun s => c * Real.exp ⟪s • u,r.1.1⟫ * laplace (Prod.fst '' I) (s • u),
    fun t => Real.exp ⟪t • v,r.1.2⟫ * laplace (Prod.fst '' J) (t • v),
    fun s => mul_pos (mul_pos pc (Real.exp_pos _)) (bi.laplace_pos _),
    fun t => mul_pos (Real.exp_pos _) (bj.laplace_pos _),?_⟩
  intro s t
  let w := ((s:ℂ) • j + (t:ℂ) • i).comp φ.symm.toContinuousLinearMap
  have eq (z : T) : w z = (↑(⟪s • u,z.1.1⟫ + ⟪t • v,z.1.2⟫):ℂ) := by
    change (s:ℂ) * j (φ.symm z) + (t:ℂ) * i (φ.symm z) = _
    rw [pj,pi,φ.apply_symm_apply,real_inner_smul_left,real_inner_smul_left,
      Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul]
  have pull : (s:ℂ) • j + (t:ℂ) • i = w.comp φ.toContinuousLinearMap := by
    ext1 z
    change _ = ((s:ℂ) • j + (t:ℂ) • i) (φ.symm (φ z))
    rw [φ.symm_apply_apply]
  have h : Fibre.laplace (jointBody I J) w =
      ↑(laplace (Prod.fst '' I) (s • u) * laplace (Prod.fst '' J) (t • v) *
        jointArea I J u v s t) := by
    rw [← joint_integral k l bi bj,← integral_complex_ofReal,Fibre.laplace]
    apply integral_congr_ae
    filter_upwards with z
    rw [eq,Complex.ofReal_exp]
  have back : Fibre.laplace (φ '' K) w =
      Complex.exp (w r) * Fibre.laplace (jointBody I J) w := by
    rw [chart,Fibre.translate_laplace (hK.compact.image φ.continuous),← mul_assoc,
      ← Complex.exp_add,add_neg_cancel,Complex.exp_zero,one_mul]
  rw [pull,changeVar hK.compact,back,h,eq,← Complex.ofReal_exp,Real.exp_add]
  push_cast
  ring

end Matheron.Boundary
