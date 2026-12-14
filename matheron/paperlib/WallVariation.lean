import WallFlux
import BoundaryVariation

open Set Metric MeasureTheory Filter ConvexBody
open scoped Pointwise RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron.Wall
open Mean Surface
open Boundary
variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
local notation "V" => EuclideanSpace ℝ (Fin n)

private theorem scale (K L : Set V) {t : ℝ} (ht : t < 1) :
    volume.real ((1-t) • K + t • L) =
      (1-t)^n * volume.real (K + (t/(1-t)) • L) := by
  have p := sub_pos.mpr ht
  have eq : (1-t) • (K + (t/(1-t)) • L) = (1-t) • K + t • L := by
    have d : (1-t) • (K + (t/(1-t)) • L) = (1-t) • K + (1-t) • ((t/(1-t)) • L) :=
      image_add ((1-t) • (LinearMap.id : V →ₗ[ℝ] V))
    rw [d,smul_smul,mul_div_cancel₀ _ p.ne']
  rw [← eq,measureReal_def,Measure.addHaar_smul_of_nonneg volume p.le,
    finrank_euclideanSpace_fin,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg p.le _)]
  rfl

/-- Subtract the interpolation with K itself. The common scaling then
multiplies a function vanishing at zero, so its derivative drops out. -/
theorem blend_deriv (hn : 1 ≤ n) (h : Body K) :
    HasDerivWithinAt (fun t => volume.real (blend K t))
      (areaTest (surface (body h)) (skew (body h))) (Ioi 0) 0 := by
  let r (t : ℝ) := t/(1-t)
  let I := Ico (0:ℝ) 1
  have i := (hasDerivAt_id' (0:ℝ)).hasDerivWithinAt (s := I)
  have f := i.const_sub (1:ℝ)
  have a : HasDerivWithinAt r 1 I 0 := by
    simpa [r] using! i.div f (by norm_num)
  have m : MapsTo r I (Ici 0) := fun _ h => div_nonneg h.1 (sub_nonneg.mpr h.2.le)
  have x := (firstVariation hn (body h) (-body h)).sub (firstVariation hn (body h) (body h))
  rw [← map_sub,coe_neg] at x
  have y := ((f.fun_pow n).mul (x.comp_of_eq 0 a m (by simp [r]))).add_const (volume.real K)
  have z : HasDerivWithinAt (fun t => volume.real (blend K t))
      (areaTest (surface (body h)) (skew (body h))) I 0 := by
    have nk : ((body h) : Set V).Nonempty := h.full.mono interior_subset
    simp only [Function.comp_apply,Pi.sub_apply,r,sub_zero,zero_div,zero_smul_set nk.neg,
      zero_smul_set nk,add_zero,sub_self,mul_zero,one_pow,mul_one,one_mul,zero_add] at y
    apply y.congr_of_mem _ (show (0:ℝ) ∈ I from ⟨le_rfl,zero_lt_one⟩)
    intro t ht
    have self : (1-t) • K + t • K = K := by
      rw [← h.convex.add_smul (sub_nonneg.mpr ht.2.le) ht.1,sub_add_cancel,one_smul]
    have s := scale K K ht.2
    rw [self] at s
    rw [blend,scale K (-K) ht.2]
    change _ = (1-t)^n * (volume.real (K + (t/(1-t)) • (-K)) -
      volume.real (K + (t/(1-t)) • K)) + volume.real K
    rw [mul_sub,← s,sub_add_cancel]
  exact (z.mono_of_mem_nhdsWithin (Ico_mem_nhdsGE zero_lt_one)).mono Ioi_subset_Ici_self

end Matheron.Wall
