import ScaledSections

open Set Filter Module
open scoped Pointwise Topology
noncomputable section
namespace Matheron
open Fibre
local notation "Plane" => ℝ × ℝ
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "Chart" => (Plane × Plane) × Plane

/-- In a variable-scale family the three-mode test forces a constant
scale on at least one side and hence a product in the original space.
The analytic hypotheses are requested only in the branch where
both scales vary. A constant scale can make the rank drop. -/
theorem productPair_of_modes {K L P Q : Set E₆} (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L)
    (sum : K = P+Q)
    (k : IsCompact P) (v : Convex ℝ P) (k' : IsCompact Q) (v' : Convex ℝ Q)
    (dp : finrank ℝ (directions P) = 4) (dq : finrank ℝ (directions Q) = 4)
    {p q : E₆ →ₗ[ℝ] Plane} {l m : E₆ →ₗ[ℝ] ℝ} {r u : E₆ → ℝ}
    (kp : LinearMap.ker p = directions Q) (kq : LinearMap.ker q = directions P)
    (h : ScaledSections P (directions Q) l r) (g : ScaledSections Q (directions P) m u)
    (form : (¬ ∀ x ∈ P, ∀ y ∈ P, r x = r y) → (¬ ∀ x ∈ Q, ∀ y ∈ Q, u x = u y) →
      Source ((p.prod l) '' P) ∧ Source ((q.prod m) '' Q) ∧
      ∃ (e : E₆ ≃ₗ[ℝ] Chart) (s t : Chart) (z : ℂ), z ≠ 0 ∧
        ∀ᶠ w in 𝓝 z, Modes.Formulas ((fun x => e x - s) '' K) ((fun x => e x - t) '' L)
          ((p.prod l) '' P) ((q.prod m) '' Q) w) :
    ((∀ x ∈ P, ∀ y ∈ P, r x = r y) ∨ (∀ x ∈ Q, ∀ y ∈ Q, u x = u y)) ∧ ProductPair K L := by
  obtain ⟨x,hx⟩ := hK.full.mono interior_subset
  rw [sum] at hx
  obtain ⟨c,hc,d,hd,_⟩ := hx
  have alt : (∀ x ∈ P, ∀ y ∈ P, r x = r y) ∨ (∀ x ∈ Q, ∀ y ∈ Q, u x = u y) := by
    by_cases left : ∀ x ∈ P, ∀ y ∈ P, r x = r y
    · exact .inl left
    by_cases right : ∀ x ∈ Q, ∀ y ∈ Q, u x = u y
    · exact .inr right
    obtain ⟨a,b,e,s,t,z,nz,f⟩ := form left right
    exact (Modes.prism_of_covariogram hK hL eq a b e s t nz f).imp
      (h.constant k kp) (g.constant k' kq)
  refine ⟨alt,productPair_of_splits hK hL eq bad ?_⟩
  rcases alt with same|same
  · exact splits_of_translates hK sum k v dq (h.translates ⟨c,hc⟩ same)
  · exact splits_of_translates hK (sum.trans (add_comm _ _)) k' v' dp (g.translates ⟨d,hd⟩ same)

end Matheron
