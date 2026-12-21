import ArcEndpoint
import LadderIntegrals

/-! Boundary case of oscillation on an unbounded domain, starting
from the actual integrals over successive affine sublevel intervals. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact
open Jumps

/-- At a joint zero, center the phase at its minimum. Each half-length
is affine between the chosen levels. The original transforms are given
by truncation in the space variable, up to phases of modulus one. -/
def AffineAtZero (A B : ℝ → ℂ) (a t : ℝ) : Prop :=
  ∃ (P : Ladder) (ψ : ℝ → ℝ), P.l.AffineLevels ψ ∧ P.r.AffineLevels ψ ∧
    P.Represents ψ A 1 t ∧ P.Represents ψ B a t

theorem AffineAtZero.expansion {A B : ℝ → ℂ} {a t : ℝ}
    (h : AffineAtZero A B a t) (ha : A t = 0) (hb : B t = 0) : JumpExpansion A B a t := by
  obtain ⟨P,ψ,hl,hr,f,g⟩ := h
  refine ⟨ℕ ⊕ ℕ,P.drops,?_⟩
  simpa only [one_mul] using (P.jump_formula hl hr f ha).and (P.jump_formula hl hr g hb)

theorem ladder_endpoint {A B : ℝ → ℂ} {a c : ℝ}
    (ca : Continuous A) (cb : Continuous B) (hA : A c ≠ 0) (hB : B c ≠ 0)
    (ha : 0 < a) (hlt : a < 1)
    (levels : ∀ t, A t = 0 → B t = 0 → AffineAtZero A B a t)
    (eq : ∀ t ∈ liveArc A B c, ‖A t‖ = ‖B t‖) :
    ∀ t, ‖A t‖ = ‖B t‖ := by
  have full := equal_arc_univ ca cb hA hB ha hlt
    (fun t hz hw => (levels t hz hw).expansion hz hw) eq
  exact fun t => eq t (full.symm ▸ mem_univ t)

end Matheron.Contact
