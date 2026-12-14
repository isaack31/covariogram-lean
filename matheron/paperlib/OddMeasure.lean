import OddDensity
import MeanTransfer

open Set Metric MeasureTheory Module ConvexBody
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.Mean
open Fibre.Modes
local notation "V" => EuclideanSpace ℝ (Fin 4)
variable {H : Set Panel}

/-- Horizontal covectors annihilate the vertical plane. The definition
works in every linear Euclidean realization of the four-space. -/
def OnWall (e : V ≃ₗ[ℝ] Panel) (u : V) : Prop := ∀ w : Plane, ⟪e.symm (0,w),u⟫ = 0

/-- Weak support of the odd part of the surface area measure.
The continuous tests are on the ambient space and integrated on the
unit sphere by areaTest. -/
def OddOnWall (H : Set Panel) : Prop :=
  ∀ e : V ≃ₗ[ℝ] Panel, ∃ D : ConvexBody V, (D : Set V) = e.symm '' H ∧
    ∀ f : C(V,ℝ), Antisymmetric f → (∀ u, OnWall e u → f u = 0) →
      areaTest (Surface.surface D) f = 0

private theorem area_even (h : Horizontal H) (e : V ≃ₗ[ℝ] Panel) (D : ConvexBody V)
    (hd : e '' (D : Set V) = H) (F : ConvexBody V)
    (sym : -(Prod.fst '' (e '' (F : Set V))) = Prod.fst '' (e '' (F : Set V))) :
    areaTest (Surface.surface D) (supportTest F) =
      areaTest (Surface.surface D) (supportTest (-F)) := by
  let : (volume : Measure Base).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : (volume : Measure Panel).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨d,_,j⟩ := Frame.affine_volume e 0
  have v := h (e '' (F : Set V)) (F.isCompact.image e.toLinearMap.continuous_of_finiteDimensional)
    (F.convex.linear_image e.toLinearMap) (F.nonempty.image _) sym
  have t := v.const_mul d
  rw [mul_zero] at t
  have k (T : ConvexBody V) (s : ℝ) :
      volume.real ((D : Set V) + s • (T : Set V)) =
        d * volume.real (H + s • (e '' (T : Set V))) := by
    rw [j (D.isCompact.add (T.isCompact.smul s))]
    simp only [sub_zero,image_add,hd]
    rw [image_smul_comm _ _ _ (map_smul _ _)]
  have r := (firstVariation (by decide) D F).sub (firstVariation (by decide) D (-F))
  have g (s : ℝ) :
      volume.real ((D : Set V) + s • (F : Set V)) -
        volume.real ((D : Set V) + s • ((-F : ConvexBody V) : Set V)) =
        d * (volume.real (H + s • (e '' (F : Set V))) -
          volume.real (H + s • (-(e '' (F : Set V))))) := by
    rw [k,k,coe_neg,image_neg,mul_sub]
  have z := t.congr (f₁ := fun s => volume.real ((D : Set V) + s • (F : Set V)) -
    volume.real ((D : Set V) + s • ((-F : ConvexBody V) : Set V))) (fun s _ => g s) (g 0)
  exact sub_eq_zero.mp ((r.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
    (z.derivWithin (uniqueDiffWithinAt_Ici _)))

private theorem projected (e : V ≃ₗ[ℝ] Panel) :
    ∃ R : V →L[ℝ] V, (∀ x, e (R x) = ((e x).1,0)) ∧
      ∀ u, OnWall e (ContinuousLinearMap.adjoint R u) := by
  let r := e.symm.toLinearMap.comp
    (((LinearMap.fst ℝ Base Plane).prod (0 : Panel →ₗ[ℝ] Plane)).comp e.toLinearMap)
  let R := r.toContinuousLinearMap
  have p (x) : e (R x) = ((e x).1,0) := e.apply_symm_apply _
  refine ⟨R,p,?_⟩
  intro u w
  have k : R (e.symm (0,w)) = 0 := by
    apply e.injective
    simp [p]
  rw [ContinuousLinearMap.adjoint_inner_right,k,inner_zero_left]

private theorem residual_even (h : Horizontal H) (e : V ≃ₗ[ℝ] Panel) (D : ConvexBody V)
    (hd : e '' (D : Set V) = H) {R : V →L[ℝ] V} (pr : ∀ x, e (R x) = ((e x).1,0))
    (T : ConvexBody V) :
    areaTest (Surface.surface D) (residual (ContinuousLinearMap.adjoint R) T) =
      areaTest (Surface.surface D) (reflect (residual (ContinuousLinearMap.adjoint R) T)) := by
  let B : ConvexBody V := ⟨R '' (T : Set V),T.convex.linear_image R.toLinearMap,
    T.isCompact.image R.continuous,T.nonempty.image _⟩
  have sym : -(Prod.fst '' (e '' ((T + -B : ConvexBody V) : Set V))) =
      Prod.fst '' (e '' ((T + -B : ConvexBody V) : Set V)) := by
    let p := (LinearMap.fst ℝ Base Plane).comp e.toLinearMap
    have q : p '' (B : Set V) = p '' (T : Set V) := by
      change p '' (R '' (T : Set V)) = _
      rw [image_image]
      have t (u) : p (R u) = p u := by
        change (e (R u)).1 = (e u).1
        rw [pr]
      simp only [t]
    rw [image_image]
    change -(p '' _) = p '' _
    rw [coe_add,coe_neg,image_add,image_neg,q,neg_add,neg_neg,add_comm]
  have eq := area_even h e D hd _ sym
  have hb (u : V) : B.innerSupportFun u = T.innerSupportFun (ContinuousLinearMap.adjoint R u) := by
    apply le_antisymm
    · apply innerSupportFun_le_iff.mpr
      rintro _ ⟨x,hx,rfl⟩
      rw [← ContinuousLinearMap.adjoint_inner_right]
      exact inner_le_innerSupportFun _ hx
    · apply innerSupportFun_le_iff.mpr
      intro x hx
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact inner_le_innerSupportFun u (K := B) (mem_image_of_mem _ hx)
  let G := residual (ContinuousLinearMap.adjoint R) T
  have diff : G - reflect G = supportTest (T + -B) - supportTest (-(T + -B)) := by
    ext x
    change (T.innerSupportFun x - T.innerSupportFun (ContinuousLinearMap.adjoint R x)) -
        (T.innerSupportFun (-x) - T.innerSupportFun (ContinuousLinearMap.adjoint R (-x))) =
      (T + -B).innerSupportFun x - (-(T + -B)).innerSupportFun x
    simp only [innerSupportFun_neg,innerSupportFun_add,neg_neg,hb]
    ring
  exact sub_eq_zero.mp (by rw [← map_sub,diff,map_sub,eq,sub_self])

theorem Horizontal.onWall (h : Horizontal H) (k : IsCompact H) (v : Convex ℝ H)
    (n : H.Nonempty) : OddOnWall H := by
  intro e
  let D : ConvexBody V := ⟨e.symm '' H,v.linear_image e.symm.toLinearMap,
    k.image e.symm.toLinearMap.continuous_of_finiteDimensional,n.image _⟩
  have hd : e '' (D : Set V) = H := by
    change e '' (e.symm '' H) = H
    simp only [image_image,e.apply_symm_apply,image_id']
  obtain ⟨R,pr,w⟩ := projected e
  refine ⟨D,rfl,?_⟩
  intro f odd zero
  exact localized (residual_even h e D hd pr) odd fun u => zero _ (w u)

end Matheron.Mean
