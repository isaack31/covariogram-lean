import CurveSplit
import JointChart

/-! The two quotient maps and one retraction form coordinates on the
ambient space. At a point contact no thickening of either chart is needed. -/
open Set MeasureTheory Module Filter Polynomial Matheron.Liu
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
local notation "X₄" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
variable {K L P Q : Set E} {W : Submodule ℝ E} {σ : E →ₗ[ℝ] W}
    {a b : BaseContact K} {f g Z : V → ℂ} {p q x y : E} {n l : ℕ}
    {R S : ℂ → ℂ[X]}

private theorem plain (P : Set E) (π : E →ₗ[ℝ] X₂) (σ : E →ₗ[ℝ] W) :
    thickChart P π σ {0} = (π.prod σ) '' P := by
  ext u
  constructor
  · rintro ⟨⟨z,w⟩,⟨hz,hw⟩,rfl⟩
    refine ⟨z,hz,?_⟩
    change w = 0 at hw
    simp [hw]
  rintro ⟨z,hz,rfl⟩
  exact ⟨(z,0),⟨hz,rfl⟩,by simp⟩

private theorem fixed {π : E →ₗ[ℝ] X₂} (ker : LinearMap.ker π = directions P)
    (hx : x ∈ P) (u) (hu : u ∈ P) : π u = π x := by
  have h : u-x ∈ directions P := Submodule.subset_span ⟨u,hu,x,hx,rfl⟩
  rwa [← ker,LinearMap.mem_ker,map_sub,sub_eq_zero] at h

theorem shared_transform (hK : Body K) (sum : K = P+Q)
    (kp : IsCompact P) (kq : IsCompact Q)
    (same : W = commonPlane P Q) (dim : finrank ℝ W = 2)
    (pa : ∀ z, (a.frame z).1 = 0 ↔ z ∈ directions P)
    (pb : ∀ z, (b.frame z).1 = 0 ↔ z ∈ directions Q)
    (ret : ∀ z : W, σ z = z) (hx : x ∈ P) (hy : y ∈ Q) :
    let I := thickChart Q (frameBase a.frame) σ {0}
    let J := thickChart P (frameBase b.frame) σ {0}
    Body (Prod.fst '' I) → Body (Prod.fst '' J) →
    ∃ d e : ℝ → ℝ, (∀ s, 0 < d s) ∧ (∀ t, 0 < e t) ∧
      ∀ s t : ℝ, exponentialTransform K ((s:ℂ) • a.axis + (t:ℂ) • b.axis) =
        ↑(d s * e t * jointArea I J a.dir b.dir s t) := by
  intro I J bi bj
  let π := frameBase a.frame
  let τ := frameBase b.frame
  have ap : LinearMap.ker π = directions P := SetLike.ext fun z => pa z
  have bp : LinearMap.ker τ = directions Q := SetLike.ext fun z => pb z
  let φ := (π.prod τ).prod σ
  have inj : Function.Injective φ := by
    intro u v e
    have z : φ (u-v) = 0 := by rw [map_sub,e,sub_self]
    change ((π (u-v),τ (u-v)),σ (u-v)) = ((0,0),0) at z
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := Prod.ext_iff.mp z |>.imp_left Prod.ext_iff.mp
    have mem : u-v ∈ W := by
      rw [same]
      exact ⟨(pa _).mp h₁,(pb _).mp h₂⟩
    apply sub_eq_zero.mp
    exact congrArg Subtype.val ((ret ⟨u-v,mem⟩).symm.trans h₃)
  let e := (LinearEquiv.ofInjectiveOfFinrankEq φ inj
    (by simp [finrank_prod,dim])).toContinuousLinearEquiv
  let r : (X₂ × X₂) × ↥W := ((π x,τ y),0)
  have form (z w : E) (hz : z ∈ P) (hw : w ∈ Q) :
      e (z+w) - r = ((π w,τ z),σ z+σ w) := by
    change ((π (z+w)-π x,τ (z+w)-τ y),σ (z+w)-0) = _
    rw [map_add,map_add,map_add,fixed ap hx _ hz,fixed bp hy _ hw,
      add_sub_cancel_left,add_sub_cancel_right,sub_zero]
  have chart : jointBody I J = (fun z => z-r) '' (e '' K) := by
    unfold I J
    rw [plain,plain,congrArg (fun S => e '' S) sum]
    ext u
    constructor
    · rintro ⟨⟨_,_⟩,⟨⟨w,hw,rfl⟩,⟨z,hz,rfl⟩⟩,rfl⟩
      exact ⟨_,⟨z+w,⟨z,hz,w,hw,rfl⟩,rfl⟩,form z w hz hw⟩
    rintro ⟨_,⟨_,⟨z,hz,w,hw,rfl⟩,rfl⟩,rfl⟩
    exact ⟨((π w,σ w),(τ z,σ z)),⟨⟨w,hw,rfl⟩,⟨z,hz,rfl⟩⟩,(form z w hz hw).symm⟩
  refine joint_transform hK ?_ ?_ bi bj e r chart (fun _ => rfl) (fun _ => rfl)
  · unfold I; rw [plain]; exact kq.image (LinearMap.continuous_of_finiteDimensional _)
  unfold J; rw [plain]; exact kp.image (LinearMap.continuous_of_finiteDimensional _)

end Matheron.Boundary
