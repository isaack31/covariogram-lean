import SectionMatrix
import FrameCopies
import ProjectedExcess

/-! No change of coordinates or Jacobian is an extra hypothesis for
the rank-four summands in the selected split. -/

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)

open Matheron.Boundary Matheron.Liu
local notation "T" => ((X × X) × X)
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "Z" => (E₆ →L[ℝ] ℂ)
variable {K : Set E₆} {p q : E₆} {φ : E₆ ≃L[ℝ] T} {f : Z → ℂ}
local notation "Map₂" => (X →L[ℝ] E₆)
variable {U : Map₂}

open Module
variable {P Q : Set E₆}

local notation "Frame" => (E₆ ≃L[ℝ] (X × EuclideanSpace ℝ (Fin 4)))

theorem choose_frame (dp : finrank ℝ (directions P) = 4)
    (dq : finrank ℝ (directions Q) = 4)
    (dim : finrank ℝ (directions P ⊓ directions Q : Submodule ℝ E₆) = 2) :
    ∃ (φ : E₆ ≃L[ℝ] T) (A B : Frame), (∀ z, (A z).1 = (φ z).1.1) ∧
      (∀ z, (B z).1 = (φ z).1.2) ∧ (∀ z, (φ z).1.1 = 0 ↔ z ∈ directions Q) ∧
      ∀ z, (φ z).1.2 = 0 ↔ z ∈ directions P := by
  obtain ⟨A,ka⟩ := rank_frame dq
  obtain ⟨B,kb⟩ := rank_frame dp
  let W := (directions P ⊓ directions Q : Submodule ℝ E₆)
  obtain ⟨C,hC⟩ := W.exists_isCompl
  let e : W ≃ₗ[ℝ] X := LinearEquiv.ofFinrankEq _ _ (by simpa using dim)
  let σ := e.toLinearMap.comp (W.projectionOnto C hC)
  let M := ((frameBase A).prod (frameBase B)).prod σ
  have inj : Function.Injective M := by
    intro x y he
    have z : M (x-y) = 0 := by rw [map_sub,he,sub_self]
    change (((A (x-y)).1,(B (x-y)).1),σ (x-y)) = ((0,0),0) at z
    obtain ⟨⟨ha,hb⟩,hc⟩ := Prod.ext_iff.mp z |>.imp_left Prod.ext_iff.mp
    let r : W := ⟨x-y,(kb _).mp hb,(ka _).mp ha⟩
    change e (W.projectionOnto C hC (r : E₆)) = 0 at hc
    rw [Submodule.projectionOnto_apply_left,e.map_eq_zero_iff] at hc
    exact sub_eq_zero.mp (congrArg Subtype.val hc)
  let f := LinearEquiv.ofInjectiveOfFinrankEq M inj (by simp [finrank_prod])
  exact ⟨f.toContinuousLinearEquiv,A,B,fun _ => rfl,fun _ => rfl,ka,kb⟩

def rowMap (φ : E₆ ≃L[ℝ] T) : E₆ →ₗ[ℝ] X :=
  (LinearMap.fst ℝ X X).comp ((LinearMap.fst ℝ (X × X) X).comp φ.toLinearEquiv.toLinearMap)

def colMap (φ : E₆ ≃L[ℝ] T) : E₆ →ₗ[ℝ] X :=
  (LinearMap.snd ℝ X X).comp ((LinearMap.fst ℝ (X × X) X).comp φ.toLinearEquiv.toLinearMap)

def fibreMap (φ : E₆ ≃L[ℝ] T) : E₆ →ₗ[ℝ] X :=
  (LinearMap.snd ℝ (X × X) X).comp φ.toLinearEquiv.toLinearMap

def plot (π σ : E₆ →ₗ[ℝ] X) (P : Set E₆) (p : E₆) :=
  (fun z => (π (z-p),σ (z-p))) '' P

theorem plot_facts (hK : Body K) (sum : K = P+Q)
    (kp : IsCompact P) (vp : Convex ℝ P) (dq : finrank ℝ (directions Q) = 4)
    {π : E₆ →ₗ[ℝ] X} (ker : LinearMap.ker π = directions Q) (σ : E₆ →ₗ[ℝ] X) (p : E₆) :
    IsCompact (plot π σ P p) ∧ Convex ℝ (plot π σ P p) ∧ Body (base (plot π σ P p)) := by
  have tr {Y : Type} [AddCommGroup Y] [Module ℝ Y] (f : E₆ →ₗ[ℝ] Y) :
      (fun z => f (z-p)) '' P = f '' P + {-(f p)} := by
    rw [add_singleton,image_image]
    exact image_congr (fun z _ => by rw [map_sub,sub_eq_add_neg])
  have proj : base (plot π σ P p) = π '' P + {-π p} := by
    rw [base,plot,image_image]
    exact tr π
  rw [proj]
  refine ⟨kp.image ((π.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)).prodMk
    (σ.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))),?_,
    SignedCaps.shifted (projected_body hK sum kp vp dq ker) _⟩
  change Convex ℝ ((fun z => (π.prod σ) (z-p)) '' P)
  rw [tr]
  exact (vp.linear_image _).add (convex_singleton _)

theorem chart_of_sum (sum : K = P+Q) (hp : p ∈ P) (hq : q ∈ Q)
    (ka : ∀ z, (φ z).1.1 = 0 ↔ z ∈ directions Q)
    (kb : ∀ z, (φ z).1.2 = 0 ↔ z ∈ directions P) :
    Chart K (plot (rowMap φ) (fibreMap φ) P p) (plot (colMap φ) (fibreMap φ) Q q) φ (p+q) := by
  have form (x y : E₆) (hx : x ∈ P) (hy : y ∈ Q) :
      φ (x+y) - φ (p+q) = (((φ (x-p)).1.1,(φ (y-q)).1.2),(φ (y-q)).2 + (φ (x-p)).2) := by
    have hx' := (kb (x-p)).mpr (Submodule.subset_span ⟨x,hx,p,hp,rfl⟩)
    have hy' := (ka (y-q)).mpr (Submodule.subset_span ⟨y,hy,q,hq,rfl⟩)
    rw [← map_sub,show x+y-(p+q) = x-p+(y-q) by abel,map_add]
    apply Prod.ext
    · apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,hx',hy',zero_add,add_zero]
    · exact add_comm _ _
  unfold Chart plot
  rw [sum]
  ext u
  constructor
  · rintro ⟨⟨_,_⟩,⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩,rfl⟩
    exact ⟨_,⟨x+y,⟨x,hx,y,hy,rfl⟩,rfl⟩,form x y hx hy⟩
  rintro ⟨_,⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩,rfl⟩
  exact ⟨(((φ (x-p)).1.1,(φ (x-p)).2),((φ (y-q)).1.2,(φ (y-q)).2)),
    ⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩,(form x y hx hy).symm⟩

theorem restrict_expansion
    (uf : UniformExpansion f {i | ∀ z ∈ directions P, i z = 0})
    (ann : ∀ v, ∀ z ∈ directions P, ⟪U v,z⟫ = 0) : UniformExpansion f (pencil U) := by
  obtain ⟨d,h⟩ := uf
  refine ⟨d,?_⟩
  rintro _ ⟨s,t,rfl⟩
  apply h
  intro z hz
  change s * (⟪U (unit2 0),z⟫:ℂ) + t * (⟪U (unit2 1),z⟫:ℂ) = 0
  simp [ann _ _ hz]

end Matheron.DoubleTilt
