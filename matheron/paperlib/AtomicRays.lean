import NormalSector
import PolygonRays
import ContactFrame
import ProjectedExcess

/-! The only quotient still needing a ray test has a positive
nonatomic excess. Keep its actual coordinate frame and measure. -/
open Set Module Matheron.Fibre.Modes Matheron.Fibre.Modes.Horizontal Matheron.Surface
open scoped Pointwise
noncomputable section
namespace Matheron.Contact.Facet
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
variable {K L P Q : Set E} {π : E →ₗ[ℝ] X}

theorem unequal_or_patch (hK : Body K) (sum : K = P+Q)
    (k : IsCompact P) (cv : Convex ℝ P) (ker : LinearMap.ker π = directions Q)
    (rank : finrank ℝ (directions Q) = 4) (asym : ¬ HasCentre ((directions Q).mkQ '' K))
    (hD : Body (π '' P)) :
    UnequalSides P Q ∨ DiffusePatch (surface (body hD)) := by
  by_cases h : DiffuseExcess (surface (body hD))
  · exact .inr h.patch
  left
  let e : X ≃ₗ[ℝ] Base := LinearEquiv.ofFinrankEq _ _ (by simp [Base,finrank_prod])
  let l := e.toLinearMap.comp π
  have kl : LinearMap.ker l = directions Q := by
    ext x
    rw [← ker,LinearMap.mem_ker,LinearMap.mem_ker]
    exact e.map_eq_zero_iff
  obtain ⟨full,bad⟩ := projected_asymmetry hK sum k cv kl rank asym
  have image : e '' (π '' P) = l '' P := by rw [image_image]; rfl
  have not_symm : ¬ HasCentre (π '' P) := by
    intro symm
    apply bad
    rw [← image]
    exact Fibre.centre_of_map (f := e.toLinearMap) symm
  have spans := two_spans hD not_symm h e
  rw [image] at spans
  obtain ⟨_,_,axes,dn,dm⟩ := spans
  exact unequal_of_normals kl (k.image l.continuous_of_finiteDimensional)
    (full.mono interior_subset) axes dn dm

/-- Each frame uses the quotient by the other summand's directions. -/
def DiffuseProjection (P Q : Set E) : Prop :=
  ∃ e : E ≃L[ℝ] X × Y, (∀ x, (e x).1 = 0 ↔ x ∈ directions Q) ∧
    ∃ hD : Body ((fun x => (e x).1) '' P), AngularDeficit hD

theorem patch_of_no_sides (hK : Body K) (sum : K = P+Q)
    (k : IsCompact P) (cv : Convex ℝ P)
    (rank : finrank ℝ (directions Q) = 4) (asym : ¬ HasCentre ((directions Q).mkQ '' K))
    (none : ¬ UnequalSides P Q) : DiffuseProjection P Q := by
  obtain ⟨e,he⟩ := Liu.rank_frame rank
  let p := (LinearMap.fst ℝ X Y).comp e.toLinearEquiv.toLinearMap
  have ker : LinearMap.ker p = directions Q := SetLike.ext fun z => he z
  have hD := Boundary.projected_body hK sum k cv rank ker
  exact ⟨e,he,hD,DiffusePatch.angular hD
    ((unequal_or_patch hK sum k cv ker rank asym hD).resolve_left none)⟩

end Matheron.Contact.Facet
