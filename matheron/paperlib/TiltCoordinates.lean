import JointWeights
import SlopeBounds
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! A single Jacobian for all three coordinates. On either horizontal
axis the product is bounded by the corresponding marginal transform. -/

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)

open Matheron.Boundary Matheron.Liu
local notation "T" => ((X × X) × X)
variable {I J : Set (X × X)} {u v w : X}
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "Z" => (E₆ →L[ℝ] ℂ)
variable {K L : Set E₆} {p q : E₆} {φ : E₆ ≃L[ℝ] T} {f g : Z → ℂ}

def first (φ : E₆ ≃L[ℝ] T) : X →L[ℝ] E₆ :=
  ContinuousLinearMap.adjoint ((ContinuousLinearMap.fst ℝ X X).comp
    ((ContinuousLinearMap.fst ℝ (X × X) X).comp φ.toContinuousLinearMap))

def second (φ : E₆ ≃L[ℝ] T) : X →L[ℝ] E₆ :=
  ContinuousLinearMap.adjoint ((ContinuousLinearMap.snd ℝ X X).comp
    ((ContinuousLinearMap.fst ℝ (X × X) X).comp φ.toContinuousLinearMap))

def vertical (φ : E₆ ≃L[ℝ] T) : X →L[ℝ] E₆ :=
  ContinuousLinearMap.adjoint ((ContinuousLinearMap.snd ℝ (X × X) X).comp φ.toContinuousLinearMap)

private theorem pairing (φ : E₆ ≃L[ℝ] T) (a b w : X) (x : E₆) :
    ⟪first φ a + second φ b + vertical φ w,x⟫ =
      ⟪a,(φ x).1.1⟫ + ⟪b,(φ x).1.2⟫ + ⟪w,(φ x).2⟫ := by
  simp only [first,second,vertical,inner_add_left,ContinuousLinearMap.adjoint_inner_left]
  rfl

/-- The chart is centred at the very same point as the transform. -/
def Chart (K : Set E₆) (I J : Set (X × X)) (φ : E₆ ≃L[ℝ] T) (z : E₆) :=
  jointBody I J = (fun y => y - φ z) '' (φ '' K)

theorem coordinates (hK : Body K) (k : IsCompact I) (l : IsCompact J)
    (d : Body (base I)) (e : Body (base J)) {z : E₆} (chart : Chart K I J φ z) :
    ∃ c > (0:ℝ), ∀ a b w : X,
      val (recentered (exponentialTransform K) z) (first φ a + second φ b + vertical φ w) =
        c * laplace (base I) a * laplace (base J) b * mean (base I) (base J) a b
          (sectionValue I J w) := by
  let : (volume : Measure (X × X)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : (volume : Measure T).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨c,pc,changeVar⟩ := Fibre.linear_laplace_pos φ
  refine ⟨c,pc,fun a b w => ?_⟩
  let m := axis (first φ a + second φ b + vertical φ w)
  let t := m.comp φ.symm.toContinuousLinearMap
  have eq (y : T) : t y = (↑(⟪a,y.1.1⟫ + ⟪b,y.1.2⟫ + ⟪w,y.2⟫):ℂ) := by
    change (↑⟪first φ a + second φ b + vertical φ w,φ.symm y⟫:ℂ) = _
    rw [pairing,φ.apply_symm_apply]
  have pull (x : E₆) : t (φ x) = m x := by
    change m (φ.symm (φ x)) = _
    rw [φ.symm_apply_apply]
  have h : Fibre.laplace (jointBody I J) t = ↑(∫ y in jointBody I J, total a b w y) := by
    rw [← integral_complex_ofReal,Fibre.laplace]
    apply integral_congr_ae
    filter_upwards with y
    rw [eq,← Complex.ofReal_exp,Real.exp_add,Real.exp_add]
    rfl
  have back : recentered (exponentialTransform K) z m =
      c * Fibre.laplace (jointBody I J) t := by
    unfold Chart at chart
    have same : t.comp φ.toContinuousLinearMap = m := ContinuousLinearMap.ext pull
    have cv := changeVar hK.compact t
    rw [same] at cv
    rw [recentered,cv,chart,Fibre.translate_laplace (hK.compact.image φ.continuous),pull]
    ring
  change (recentered (exponentialTransform K) z m).re = _
  rw [back,h,← Complex.ofReal_mul,Complex.ofReal_re,(weighted_fubini k l a b w).2,mean]
  have pd := d.laplace_pos a
  have pe := e.laplace_pos b
  field_simp

theorem val_product (fac : Factorization K L f g) (sf : ShiftBound (recentered f p))
    (q x : E₆) :
    val (recentered f p) x * val (recentered g q) x =
      val (recentered (exponentialTransform K) (p+q)) x := by
  have h : recentered (exponentialTransform K) (p+q) (axis x) =
      recentered f p (axis x) * recentered g q (axis x) := by
    rw [recentered,recentered,recentered,fac.left,map_add,neg_add,Complex.exp_add]
    ring
  obtain ⟨_,r,_⟩ := sf
  simp only [val,h,Complex.mul_re,r,Complex.ofReal_im,zero_mul,sub_zero]

/-- At zero vertical tilt, only the upper bound on the section areas is used. -/
theorem axes_bounds (hK : Body K) (k : IsCompact I) (l : IsCompact J)
    (d : Body (base I)) (e : Body (base J)) (chart : Chart K I J φ (p+q))
    (fac : Factorization K L f g) (sf : ShiftBound (recentered f p)) :
    (∃ B : ℝ, ∀ a, val (recentered f p) (first φ a) * val (recentered g q) (first φ a) ≤
      B * laplace (base I) a) ∧
    (∃ B : ℝ, ∀ b, val (recentered g q) (second φ b) * val (recentered f p) (second φ b) ≤
      B * laplace (base J) b) := by
  obtain ⟨c,pc,eq⟩ := coordinates hK k l d e chart
  obtain ⟨M,_,bd⟩ := section_bound k l 0
  have upper (a b : X) :
      val (recentered (exponentialTransform K) (p+q)) (first φ a + second φ b) ≤
        c * laplace (base I) a * laplace (base J) b * M := by
    have h := eq a b 0
    rw [map_zero,add_zero] at h
    rw [h]
    exact mul_le_mul_of_nonneg_left (mean_le d e _ _ (weighted_fubini k l a b 0).1
      (fun x _ y _ => (le_abs_self _).trans (bd x y)))
      (mul_pos (mul_pos pc (d.laplace_pos _)) (e.laplace_pos _)).le
  refine ⟨⟨c * laplace (base J) 0 * M,fun a => ?_⟩,⟨c * laplace (base I) 0 * M,fun b => ?_⟩⟩
  · have h := upper a 0
    rw [map_zero,add_zero] at h
    rw [val_product fac sf]
    exact h.trans_eq (by ring)
  · have h := upper 0 b
    rw [map_zero,zero_add] at h
    rw [mul_comm,val_product fac sf]
    exact h.trans_eq (by ring)

end Matheron.DoubleTilt
