import MomentAxes
import WallTest

open Set Module
noncomputable section
namespace Matheron
open Fibre Fibre.Modes
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {K L P Q : Set E₆} {p q z : E₆ →ₗ[ℝ] Base}

/-- One affine coordinate of the symmetry centres suffices. The two
templates, affine functions and scale functions may all differ. -/
theorem productPair_of_homothetic_sections
    (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (bad : ¬ Equivalent K L) (a : AmbiguousSplit K L P Q)
    (dp : finrank ℝ (directions P) = 4) (dq : finrank ℝ (directions Q) = 4)
    (ap : ¬ HasCentre ((directions Q).mkQ '' K)) (aq : ¬ HasCentre ((directions P).mkQ '' K))
    (kp : LinearMap.ker p = directions Q) (kq : LinearMap.ker q = directions P)
    (iz : Function.Injective (z.comp (directions P ⊓ directions Q : Submodule ℝ E₆).subtype))
    {l : Base →ₗ[ℝ] ℝ} (hl : l ≠ 0) {r s : Base → ℝ}
    (H : HomotheticSections P p z l r) (J : HomotheticSections Q q z l s) :
    ((∀ x ∈ p '' P, ∀ y ∈ p '' P, r x = r y) ∨
      (∀ x ∈ q '' Q, ∀ y ∈ q '' Q, s x = s y)) ∧ ProductPair K L := by
  obtain ⟨e,he⟩ := height_axes hl
  obtain ⟨b,hb,C,F⟩ := H.aligned he
  obtain ⟨c,hc,D,G⟩ := J.aligned he
  have inj : Function.Injective ((e.toLinearMap.comp z).comp
      (directions P ⊓ directions Q : Submodule ℝ E₆).subtype) :=
    fun _ _ h => iz (e.injective h)
  obtain ⟨alt,prod⟩ := productPair_of_affine_copies hK hL eq bad a dp dq ap aq kp kq inj F G
  refine ⟨?_,prod⟩
  rcases alt with left|right
  · exact .inl fun x hx y hy => mul_left_cancel₀ hb.ne' (left x hx y hy)
  · exact .inr fun x hx y hy => mul_left_cancel₀ hc.ne' (right x hx y hy)

def NoCommonHeight (P Q : Set E₆) : Prop :=
  ∀ (p q z : E₆ →ₗ[ℝ] Base), LinearMap.ker p = directions Q → LinearMap.ker q = directions P →
    Function.Injective (z.comp (directions P ⊓ directions Q : Submodule ℝ E₆).subtype) →
    ∀ l : Base →ₗ[ℝ] ℝ, l ≠ 0 → ∀ r s,
      ¬ (HomotheticSections P p z l r ∧ HomotheticSections Q q z l s)

/-- Both strict wall inequalities and the absence of a common affine
coordinate on homothetic families hold for the very same split. -/
theorem moment_frontier (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (bad : ¬ Equivalent K L) (fail : ¬ ProductPair K L) :
    ∃ P Q, PlaneOverlap K L P Q ∧ NoCommonHeight P Q ∧ Nonempty (Mean.Frame P Q) ∧
      ∀ c : Mean.Frame P Q, ∃ A B : Mean.Sheets, A.panel = c.flat '' P ∧ B.panel = c.swap.flat '' Q ∧
        ∀ b : Base ≃ₗ[ℝ] Mean.Plane,
          Wall.Obstruction (Wall.coordinates b '' Wall.enlarged c B.mean) ∧
          Wall.Obstruction (Wall.coordinates b '' Wall.enlarged c.swap A.mean) := by
  obtain ⟨P,Q,t,f⟩ := Wall.boundary_frontier hK hL eq bad fail
  refine ⟨P,Q,t,?_,f⟩
  obtain ⟨a,dp,dq,_,ap,aq,_⟩ := t
  rintro p q z kp kq iz l hl r s ⟨H,J⟩
  exact fail (productPair_of_homothetic_sections hK hL eq bad a dp dq ap aq kp kq iz hl H J).2

end Matheron
