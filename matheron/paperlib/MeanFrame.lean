import MeanSlices

open Set Metric MeasureTheory Module
open scoped Pointwise
noncomputable section
namespace Matheron.Mean
open Fibre.Modes
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {K L P Q : Set E₆}

structure Frame (P Q : Set E₆) where
  p : E₆ →ₗ[ℝ] Base
  q : E₆ →ₗ[ℝ] Base
  z : E₆ →ₗ[ℝ] Plane
  kp : LinearMap.ker p = directions Q
  kq : LinearMap.ker q = directions P
  inj : Function.Injective ((p.prod q).prod z)

theorem dir_neg (Q : Set E₆) : directions (-Q) = directions Q := by
  rw [directions,directions,sub_eq_add_neg,neg_neg,add_comm,← sub_eq_add_neg]

namespace Frame
variable (c : Frame P Q)

def chart : E₆ ≃ₗ[ℝ] Space :=
  LinearEquiv.ofInjectiveOfFinrankEq _ c.inj (by simp [Space,Base,Plane,finrank_prod])

theorem form (u : E₆) : c.chart u = ((c.p u,c.q u),c.z u) := rfl

def swap : Frame Q P where
  p := c.q
  q := c.p
  z := c.z
  kp := c.kq
  kq := c.kp
  inj := by
    intro x y h
    apply c.inj
    simp only [LinearMap.prod_apply,Function.prod,Prod.mk.injEq] at h ⊢
    exact ⟨h.1.symm,h.2⟩

def minus : Frame P (-Q) where
  p := c.p
  q := -c.q
  z := c.z
  kp := c.kp.trans (dir_neg Q).symm
  kq := by rw [LinearMap.ker_neg,c.kq]
  inj := by
    intro x y h
    apply c.inj
    simpa only [LinearMap.prod_apply,Function.prod,Prod.mk.injEq,LinearMap.neg_apply,neg_inj] using h

def of_maps (p q : E₆ →ₗ[ℝ] Base) (z : E₆ →ₗ[ℝ] Plane)
    (kp : LinearMap.ker p = directions Q) (kq : LinearMap.ker q = directions P)
    (iz : Function.Injective (z.comp (directions P ⊓ directions Q : Submodule ℝ E₆).subtype)) :
    Frame P Q := by
  refine ⟨p,q,z,kp,kq,?_⟩
  intro x y he
  simp only [LinearMap.prod_apply,Function.prod,Prod.mk.injEq] at he
  have w : x-y ∈ (directions P ⊓ directions Q : Submodule ℝ E₆) := by
    rw [← kp,← kq]
    exact ⟨LinearMap.mem_ker.mpr (by rw [map_sub,he.1.2,sub_self]),
      LinearMap.mem_ker.mpr (by rw [map_sub,he.1.1,sub_self])⟩
  have j : (⟨x-y,w⟩ : ↥(directions P ⊓ directions Q : Submodule ℝ E₆)) = 0 :=
    iz (show z (x-y) = z 0 by rw [map_sub,he.2,sub_self,map_zero])
  exact sub_eq_zero.mp (congrArg Subtype.val j)

private theorem horizontal {S : Submodule ℝ E₆} (d : finrank ℝ S = 4) :
    ∃ p : E₆ →ₗ[ℝ] Base, LinearMap.ker p = S := by
  have j := S.finrank_quotient_add_finrank
  rw [d,finrank_euclideanSpace_fin] at j
  let e : (E₆ ⧸ S) ≃ₗ[ℝ] Base := LinearEquiv.ofFinrankEq _ _ (by simp [Base,finrank_prod];omega)
  refine ⟨e.toLinearMap.comp S.mkQ,?_⟩
  ext x
  exact e.map_eq_zero_iff.trans (Submodule.Quotient.mk_eq_zero _)

theorem exists_frame (h : PlaneOverlap K L P Q) : Nonempty (Frame P Q) := by
  obtain ⟨_,dp,dq,d,_⟩ := h
  obtain ⟨p,kp⟩ := horizontal dq
  obtain ⟨q,kq⟩ := horizontal dp
  let W := directions P ⊓ directions Q
  obtain ⟨U,hu⟩ := W.exists_isCompl
  let w : W ≃ₗ[ℝ] Plane := LinearEquiv.ofFinrankEq _ _ (by simpa [Plane] using d)
  let z := w.toLinearMap.comp (W.projectionOnto U hu)
  refine ⟨of_maps p q z kp kq ?_⟩
  intro x y e
  change w (W.projectionOnto U hu (x : E₆)) = w (W.projectionOnto U hu (y : E₆)) at e
  rw [Submodule.projectionOnto_apply_left,Submodule.projectionOnto_apply_left] at e
  exact w.injective e

theorem same {a : E₆} (ha : a ∈ P) (x) (hx : x ∈ P) : c.q x = c.q a := by
  have h : x-a ∈ directions P := Submodule.subset_span ⟨x,hx,a,ha,rfl⟩
  rwa [← c.kq,LinearMap.mem_ker,map_sub,sub_eq_zero] at h

def flat : E₆ →ₗ[ℝ] Panel := c.p.prod c.z

theorem base : Prod.fst '' (c.flat '' P) = c.p '' P := by rw [image_image];rfl

theorem sheets (hK : Body K) (sum : K = P+Q) (k : IsCompact P) (v : Convex ℝ P) :
    ∃ A : Sheets, A.panel = c.flat '' P := by
  refine Sheets.of_panel (k.image c.flat.continuous_of_finiteDimensional) (v.linear_image _) ?_
  rw [c.base]
  obtain ⟨x,hx⟩ := hK.full.mono interior_subset
  rw [sum] at hx
  obtain ⟨_,_,a,ha,_⟩ := hx
  have sur : Function.Surjective c.p := by
    intro x
    obtain ⟨u,hu⟩ := c.chart.surjective ((x,0),0)
    exact ⟨u,congrArg (fun w : Space => w.1.1) hu⟩
  have full : (interior (c.p '' P)).Nonempty := by
    have op : IsOpenMap (fun x => c.p x - c.p a) :=
      (Homeomorph.subRight (c.p a)).isOpenMap.comp (c.p.isOpenMap_of_finiteDimensional sur)
    apply (hK.full.image (fun x => c.p x - c.p a)).mono
    apply (op.image_interior_subset K).trans
    apply interior_mono
    rw [sum]
    rintro _ ⟨_,⟨u,hu,w,hw,rfl⟩,rfl⟩
    have e : c.p w = c.p a := c.swap.same ha w hw
    exact ⟨u,hu,by simp [e]⟩
  exact ENNReal.toReal_pos ((isOpen_interior.measure_pos volume full).trans_le
    (measure_mono interior_subset)).ne' (k.image c.p.continuous_of_finiteDimensional).measure_lt_top.ne

end Frame
end Matheron.Mean
