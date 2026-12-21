import EndpointPhase
import CommonGerm
import TransformCoordinates

/-! The two coordinate integrals for a parallelogram are normalized
by their value at the origin. This determines the Jacobian without a
choice of orientation or of Haar measure on a segment. -/
open Set MeasureTheory Module Matheron.Contact Matheron.Liu
open scoped Pointwise
noncomputable section
namespace Matheron.Boundary.Endpoint
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "W" => (X →L[ℝ] ℂ)
local notation "Pair" => ℝ × ℝ
variable {a b : X}

theorem rod_compact (a : X) : IsCompact (rod a) := by
  rw [rod,segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

theorem differentiable_uniform (a : X) (w : W) :
    Differentiable ℂ (fun z : ℂ => uniform a (z • w)) := by
  have hol := transform_image_entire (S := Icc (-1:ℝ) 1) isCompact_Icc
    (a := fun r : ℝ => r • a) (by fun_prop)
  exact (show Differentiable ℂ (fun z : ℂ =>
    ∫ r in Icc (-1:ℝ) 1, Complex.exp ((z • w) (r • a))) from
      fun z => ((hol _ (mem_univ _)).differentiableAt.comp z
        (along w).differentiableAt)).div_const _

theorem uniform_zero (a : X) : uniform a 0 = 1 := by
  norm_num [uniform,setIntegral_const,Complex.real_smul,Real.volume_real_Icc_of_le]

theorem rod_transform (body : Body (rod a + rod b)) (w : W) :
    Fibre.laplace (rod a + rod b) w =
      uniform a w * (volume.real (rod a + rod b) * uniform b w) := by
  let L : Pair →ₗ[ℝ] X := (LinearMap.fst ℝ ℝ ℝ).smulRight a +
    (LinearMap.snd ℝ ℝ ℝ).smulRight b
  let I := Icc (-1:ℝ) 1
  have fills : L '' (I ×ˢ I) = rod a + rod b := by
    ext x
    constructor
    · rintro ⟨⟨r,s⟩,⟨hr,hs⟩,rfl⟩
      exact ⟨_,param.mpr ⟨r,hr,rfl⟩,_,param.mpr ⟨s,hs,rfl⟩,rfl⟩
    rintro ⟨u,hu,v,hv,rfl⟩
    obtain ⟨r,hr,rfl⟩ := param.mp hu
    obtain ⟨s,hs,rfl⟩ := param.mp hv
    exact ⟨(r,s),⟨hr,hs⟩,rfl⟩
  have sur : Function.Surjective L := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_nonempty_interior'
    have sub : rod a + rod b ⊆ LinearMap.range L := by
      rw [← fills]
      exact image_subset_range _ _
    exact body.full.mono (interior_mono sub)
  have size : finrank ℝ Pair = finrank ℝ X := by simp
  let f := (LinearEquiv.ofBijective L
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank size).mpr sur,sur⟩).toContinuousLinearEquiv
  have coords : f.symm '' (rod a + rod b) = I ×ˢ I := by
    change f '' (I ×ˢ I) = rod a + rod b at fills
    rw [← fills,image_image]
    simp
  let : (volume : Measure Pair).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨c,_,map⟩ := Fibre.linear_laplace f.symm
  have formula (v : W) : Fibre.laplace (rod a + rod b) v =
      (4*c) * uniform a v * uniform b v := by
    have e := map body.compact (v.comp f.toContinuousLinearMap)
    have id : (v.comp f.toContinuousLinearMap).comp f.symm.toContinuousLinearMap = v := by
      ext x
      simp
    rw [id,coords,Fibre.laplace,Measure.volume_eq_prod] at e
    refine e.trans ?_
    have prod := setIntegral_prod_mul (μ := volume) (ν := volume)
      (fun r : ℝ => Complex.exp (v (r • a))) (fun s : ℝ => Complex.exp (v (s • b))) I I
    have eq (p : Pair) : Complex.exp ((v.comp f.toContinuousLinearMap) p) =
        Complex.exp (v (p.1 • a)) * Complex.exp (v (p.2 • b)) := by
      change Complex.exp (v (p.1 • a + p.2 • b)) = _
      rw [map_add,Complex.exp_add]
    simp_rw [eq]
    rw [prod]
    unfold I uniform
    ring
  have scale := formula 0
  simp only [uniform_zero,mul_one] at scale
  have orig : Fibre.laplace (rod a + rod b) 0 = volume.real (rod a + rod b) := by
    simp [Fibre.laplace,Complex.real_smul]
  rw [orig] at scale
  rw [formula,← scale]
  ring

end Matheron.Boundary.Endpoint
