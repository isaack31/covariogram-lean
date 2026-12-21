import GridZeros
import TransformCoordinates
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Transform and boundary of a parallelogram in affine coordinates. -/
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Matheron.Boundary
local notation "Pair" => ℝ × ℝ
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] {T : Set Y}

def unitSquare : Set Pair := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1

private theorem unit_period {a : ℂ} (zero : (∫ x in Icc (0:ℝ) 1, Complex.exp (a*x)) = 0) :
    a ∈ periods := by
  have nz : a ≠ 0 := by
    rintro rfl
    norm_num at zero
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    integral_exp_mul_complex nz,Complex.ofReal_one,mul_one,Complex.ofReal_zero,
    mul_zero,Complex.exp_zero] at zero
  exact ⟨nz,sub_eq_zero.mp ((div_eq_zero_iff.mp zero).resolve_right nz)⟩

private theorem square_period {a b : ℂ}
    (zero : (∫ p in unitSquare, Complex.exp (a*p.1 + b*p.2)) = 0) :
    a ∈ periods ∨ b ∈ periods := by
  simp_rw [Complex.exp_add] at zero
  have eq := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun x : ℝ => Complex.exp (a*x)) (fun y : ℝ => Complex.exp (b*y)) (Icc 0 1) (Icc 0 1)
  exact (mul_eq_zero.mp (eq.symm.trans zero)).imp unit_period unit_period

def squareForm (a b : ℂ) : Pair →L[ℝ] ℂ :=
  a • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
  b • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))

theorem parallelogram_period (kt : IsCompact T) (e : Y ≃L[ℝ] Pair) (c : Pair)
    (shape : (fun y => e y - c) '' T = unitSquare) {a b : ℂ}
    (zero : (∫ y in T, Complex.exp (a*(e y).1 + b*(e y).2)) = 0) :
    a ∈ periods ∨ b ∈ periods := by
  let : (volume : Measure Pair).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨k,nz,lin⟩ := Fibre.linear_laplace e
  have shift : (fun p => p-c) '' (e '' T) = unitSquare := by rw [image_image]; exact shape
  have h : exponentialTransform T ((squareForm a b).comp e.toContinuousLinearMap) = 0 := zero
  rw [lin kt] at h
  apply square_period
  change Fibre.laplace unitSquare (squareForm a b) = 0
  rw [← shift,Fibre.translate_laplace (kt.image e.continuous), (mul_eq_zero.mp h).resolve_left nz,mul_zero]

omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem square_edge (kt : IsCompact T) (e : Y ≃L[ℝ] Pair) (c : Pair)
    (shape : (fun y => e y - c) '' T = unitSquare) (p : ↥(frontier T)) :
    ((e p - c).1 : ℂ) = 0 ∨ ((e p - c).1 : ℂ) = 1 ∨
    ((e p - c).2 : ℂ) = 0 ∨ ((e p - c).2 : ℂ) = 1 := by
  let f (z : Y) := e z - c
  have hz : f p ∈ unitSquare := shape ▸ mem_image_of_mem _ (kt.isClosed.frontier_subset p.2)
  have he : f ⁻¹' unitSquare = T := by
    rw [← shape]
    exact preimage_image_eq _ (fun x y eq => e.injective (sub_left_inj.mp eq))
  simp only [Complex.ofReal_eq_zero,Complex.ofReal_eq_one]
  by_contra! h
  have hf : Continuous f := e.continuous.sub continuous_const
  have sub : Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1 ⊆ unitSquare := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have near : f p ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1 :=
    ⟨⟨lt_of_le_of_ne hz.1.1 (Ne.symm h.1),lt_of_le_of_ne hz.1.2 h.2.1⟩,
      ⟨lt_of_le_of_ne hz.2.1 (Ne.symm h.2.2.1),lt_of_le_of_ne hz.2.2 h.2.2.2⟩⟩
  apply p.2.2
  have inside : f ⁻¹' unitSquare ∈ 𝓝 (p:Y) :=
    hf.continuousAt (mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds near) sub)
  rw [he] at inside
  exact mem_interior_iff_mem_nhds.mpr inside

end Matheron.Boundary
