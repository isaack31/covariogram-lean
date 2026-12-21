import ClassificationSix
import VerifyAxioms

/-! The two forms of Corollary 59, checked without the rest of the audit. -/
open MeasureTheory Set Matheron
local notation "E₆" => EuclideanSpace ℝ (Fin 6)

-- Corollary 59 with the statement expanded in the language of Mathlib.
-- In particular the two bodies use the same linear map.
open scoped Pointwise in
theorem Matheron.classification_six_expanded {K L : Set E₆}
    (cK : Convex ℝ K) (kK : IsCompact K) (iK : (interior K).Nonempty)
    (cL : Convex ℝ L) (kL : IsCompact L) (iL : (interior L).Nonempty) :
    ((∀ x : E₆, volume {y | y ∈ K ∧ y - x ∈ K} = volume {y | y ∈ L ∧ y - x ∈ L}) ∧
      ¬ ((∃ a : E₆, ∀ x : E₆, x ∈ K ↔ x + a ∈ L) ∨ (∃ a : E₆, ∀ x : E₆, x ∈ K ↔ a - x ∈ L))) ↔
    ∃ (X Y : Submodule ℝ E₆) (_ : IsCompl X Y) (e : E₆ ≃ₗ[ℝ] (X × Y))
      (A : Set X) (B : Set Y) (s t : X × Y),
      ((Module.finrank ℝ X = 2 ∧ Module.finrank ℝ Y = 4) ∨
        (Module.finrank ℝ X = 3 ∧ Module.finrank ℝ Y = 3)) ∧
      (Convex ℝ A ∧ IsCompact A ∧ (interior A).Nonempty ∧
        ¬ ∃ c : X, ∀ x : X, x ∈ A ↔ c - x ∈ A) ∧
      (Convex ℝ B ∧ IsCompact B ∧ (interior B).Nonempty ∧
        ¬ ∃ c : Y, ∀ x : Y, x ∈ B ↔ c - x ∈ B) ∧
      (fun x => e x - s) '' K = A ×ˢ B ∧
      ((fun x => e x - t) '' L = A ×ˢ (-B) ∨ (fun x => e x - t) '' L = (-A) ×ˢ B) := by
  change ((∀ x : E₆, covariogram K x = covariogram L x) ∧ ¬ Equivalent K L) ↔ _
  rw [← funext_iff]
  refine (classification_six (K := K) (L := L) ⟨cK,kK,iK⟩ ⟨cL,kL,iL⟩).trans ?_
  constructor
  · rintro ⟨X,Y,comp,e,A,B,s,t,d,a,b,k,l⟩
    exact ⟨X,Y,comp,e,A,B,s,t,d,⟨a.convex,a.compact,a.full,a.asymmetric⟩,
      ⟨b.convex,b.compact,b.full,b.asymmetric⟩,k,l⟩
  rintro ⟨X,Y,comp,e,A,B,s,t,d,⟨a₁,a₂,a₃,a₄⟩,⟨b₁,b₂,b₃,b₄⟩,k,l⟩
  exact ⟨X,Y,comp,e,A,B,s,t,d,⟨a₁,a₂,a₃,a₄⟩,⟨b₁,b₂,b₃,b₄⟩,k,l⟩

run_cmd Lean.Elab.Command.liftCoreM do
  auditMatheronDeclaration ``Matheron.classification_six
  auditMatheronDeclaration ``Matheron.classification_six_expanded
