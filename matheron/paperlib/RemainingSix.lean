import SquareRegularity
import BoundaryWitness
import ParallelRemainders

open Set Module MeasureTheory
open scoped Pointwise
noncomputable section
namespace Matheron
open Fibre Fibre.Modes
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {K L P Q : Set E₆} {p q z : E₆ →ₗ[ℝ] Base}

/-- Parallelograms with common edge directions, possibly thickened
by two different fixed symmetric sets, in the shared plane. -/
theorem productPair_of_parallel_sections
    (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (bad : ¬ Equivalent K L) (a : AmbiguousSplit K L P Q)
    (dp : finrank ℝ (directions P) = 4) (dq : finrank ℝ (directions Q) = 4)
    (ap : ¬ HasCentre ((directions Q).mkQ '' K))
    (aq : ¬ HasCentre ((directions P).mkQ '' K))
    (kp : LinearMap.ker p = directions Q) (kq : LinearMap.ker q = directions P)
    (iz : Function.Injective (z.comp (directions P ⊓ directions Q : Submodule ℝ E₆).subtype))
    {r s : Base → ℝ} (F : Parallel P p z r) (G : Parallel Q q z s) :
    ((∀ x ∈ p '' P, ∀ y ∈ p '' P, r x = r y) ∨
      (∀ x ∈ q '' Q, ∀ y ∈ q '' Q, s x = s y)) ∧ ProductPair K L := by
  obtain ⟨U,hu⟩ := F.family a.left.1 a.left.2.1
  obtain ⟨V,hv⟩ := G.family a.right.1 a.right.2.1
  obtain ⟨alt,prod⟩ := productPair_of_families hK hL eq bad a dp dq ap aq kp kq iz U V
  refine ⟨?_,prod⟩
  rw [U.base,V.base]
  rcases alt with c|c
  · exact Or.inl fun x hx y hy => (hu x hx).symm.trans ((c _ hx _ hy).trans (hu y hy))
  · exact Or.inr fun x hx y hy => (hv x hx).symm.trans ((c _ hx _ hy).trans (hv y hy))

/-- Pure homothetic parallelograms in the same frame on both sides.
A section with zero scale is allowed. -/
theorem productPair_of_parallelograms
    (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (bad : ¬ Equivalent K L) (a : AmbiguousSplit K L P Q)
    (dp : finrank ℝ (directions P) = 4) (dq : finrank ℝ (directions Q) = 4)
    (ap : ¬ HasCentre ((directions Q).mkQ '' K))
    (aq : ¬ HasCentre ((directions P).mkQ '' K))
    (kp : LinearMap.ker p = directions Q) (kq : LinearMap.ker q = directions P)
    (iz : Function.Injective (z.comp (directions P ⊓ directions Q : Submodule ℝ E₆).subtype))
    {r s : Base → ℝ}
    (F : ∀ x ∈ p '' P, 0 ≤ r x ∧ ∃ c : Base, planeSection P p z x = {c} + box (r x))
    (G : ∀ x ∈ q '' Q, 0 ≤ s x ∧ ∃ c : Base, planeSection Q q z x = {c} + box (s x)) :
    ((∀ x ∈ p '' P, ∀ y ∈ p '' P, r x = r y) ∨
      (∀ x ∈ q '' Q, ∀ y ∈ q '' Q, s x = s y)) ∧ ProductPair K L := by
  apply productPair_of_parallel_sections hK hL eq bad a dp dq ap aq kp kq iz
  · exact ⟨{0},isCompact_singleton,convex_singleton _,singleton_nonempty _,by simp,
      by simpa using F⟩
  · exact ⟨{0},isCompact_singleton,convex_singleton _,singleton_nonempty _,by simp,
      by simpa using G⟩

/-- The area of every interior fibre strictly exceeds every positive
essential lower bound at the boundary, for each fixed thickening. -/
def StrictInterior (P Q : Set E₆) : Prop :=
  ∀ (p : E₆ →ₗ[ℝ] Plane), LinearMap.ker p = directions Q →
  ∀ T : Set ↥(directions P ⊓ directions Q : Submodule ℝ E₆),
  IsCompact T → Convex ℝ T → T.Nonempty → ∀ μ : Measure Plane,
  frontier (p '' P) ⊆ μ.support → ∀ c : ℝ, 0 < c →
  (∀ᵐ y ∂μ, ∃ x ∈ P, p x = y ∧ c ≤ Boundary.area P T x) →
  ∀ a ∈ P, p a ∈ interior (p '' P) → c < Boundary.area P T a

private theorem strict_interior (k : IsCompact P) (v : Convex ℝ P)
    (d : finrank ℝ (directions P ⊓ directions Q : Submodule ℝ E₆) = 2)
    (fail : ¬ UniformVolume P (directions Q)) : StrictInterior P Q := by
  intro l ker T kt vt nt μ support c hc bound a ha ia
  have lo := Boundary.lower_of_boundary k v (by rw [ker]) d kt vt nt support bound
  exact lt_of_not_ge fun le => fail
    (Boundary.uniform_of_interior_min k v ker d kt vt nt hc lo ha ia le)

structure RemainingOverlap (K L P Q : Set E₆) : Prop where
  prior : IrreducibleOverlap K L P Q
  remainders : ¬ ParallelRemainders P Q ∧ ¬ ParallelRemainders Q P
  interior : StrictInterior P Q ∧ StrictInterior Q P
  shapes : ∀ (p q z : E₆ →ₗ[ℝ] Base), LinearMap.ker p = directions Q →
    LinearMap.ker q = directions P →
    Function.Injective (z.comp (directions P ⊓ directions Q : Submodule ℝ E₆).subtype) →
    ∀ r s : Base → ℝ, ¬ (Parallel P p z r ∧ Parallel Q q z s)

theorem PlaneOverlap.remaining (u : PlaneOverlap K L P Q) (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L) (fail : ¬ ProductPair K L) :
    RemainingOverlap K L P Q := by
  have h := u.irreducible hK hL eq bad fail
  obtain ⟨a,dp,dq,d,ap,aq,_⟩ := h.plane
  refine ⟨h,h.no_parallel hK hL eq bad,⟨strict_interior a.left.1 a.left.2.1 d h.variesP,
    strict_interior a.right.1 a.right.2.1 (by rw [inf_comm];exact d) h.variesQ⟩,?_⟩
  rintro p q z kp kq iz r s ⟨F,G⟩
  exact fail (productPair_of_parallel_sections hK hL eq bad a dp dq ap aq kp kq iz F G).2

/-- Necessary conditions on a counterexample to the product
classification. No existence of such a pair is asserted. -/
theorem remaining_six (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (bad : ¬ Equivalent K L) (fail : ¬ ProductPair K L) :
    ∃ P Q, RemainingOverlap K L P Q := by
  obtain ⟨P,Q,u⟩ := six_frontier hK hL eq bad fail
  exact ⟨P,Q,u.remaining hK hL eq bad fail⟩

end Matheron
