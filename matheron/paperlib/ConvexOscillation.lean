import ClosedPhase
import RecenterWave

/-! Oscillation on every common nonzero component of two improper
profiles. Neither slope cutoffs, jump expansions nor oscillation
hypotheses occur in the statement. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact

namespace ClosedPhase
variable {J : Set ℝ} {φ : ℝ → ℝ} (p : ClosedPhase J φ)
    {A B : ℝ → ℂ} {a c : ℝ}
include p

/-- Existence and uniqueness of the improper profile, with independent
left and right truncations in the effective domain. -/
theorem existsUnique_profile (ha : 0 < a) : ∃! A, ImproperProfile J φ a A :=
  ⟨p.supported.H a,p.supported.improper ha,fun _ h => h.unique (p.supported.improper ha)⟩

theorem continuous_profile (ha : 0 < a) (h : ImproperProfile J φ a A) : Continuous A := by
  rw [h.unique (p.supported.improper ha)]
  exact p.supported.continuous ha

theorem sublevels (ha : 0 < a) (f : ImproperProfile J φ 1 A) (g : ImproperProfile J φ a B)
    (t : ℝ) : Nonempty (SublevelPair A B a t) := by
  rw [f.unique (p.supported.improper zero_lt_one),g.unique (p.supported.improper ha)]
  exact p.supported.pair p.supported_closed p.live ha t

theorem windows (ha : 0 < a) (f : ImproperProfile J φ 1 A) (g : ImproperProfile J φ a B) :
    Nonempty (WindowData A B a) := by
  rw [f.unique (p.supported.improper zero_lt_one),g.unique (p.supported.improper ha)]
  exact ⟨p.supported.windows ha (p.supported.positive_cut p.live)
    (p.supported.polynomial p.growth)⟩

/-- Two distinct positive scales cannot have equal modulus on a whole
component on which both profiles are nonzero. -/
theorem oscillation (ha : 0 < a) (hlt : a < 1)
    (f : ImproperProfile J φ 1 A) (g : ImproperProfile J φ a B)
    (hA : A c ≠ 0) (hB : B c ≠ 0) :
    ∃ t ∈ connectedComponentIn {x | A x ≠ 0 ∧ B x ≠ 0} c, ‖A t‖ ≠ ‖B t‖ := by
  obtain ⟨w⟩ := p.windows ha f g
  by_contra none
  have eq : ∀ t ∈ liveArc A B c, ‖A t‖ = ‖B t‖ :=
    fun t ht => Classical.byContradiction fun ne => none ⟨t,ht,ne⟩
  apply w.oscillation ha hlt
  exact ladder_endpoint (p.continuous_profile zero_lt_one f) (p.continuous_profile ha g)
    hA hB ha hlt (fun t hz _ => (p.sublevels ha f g t).elim fun d => d.affine hz) eq
end ClosedPhase

end Matheron.Contact
