import PlaneCharts

/-! Propagating polygonality under the geometric alternative on
each contact pair. A point is permitted as an individual summand. -/
open Set Matheron.FourRays
open scoped Pointwise
noncomputable section
namespace Matheron.Boundary

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Set E}

/-- Only the nonpolygonal case of the alternative is needed here.
The rationality of polygon vertices plays no role. -/
def ContactAlternative (A B : Set E) : Prop :=
  ¬ FiniteHull (A+B) → (∃ a : ℝ, A = a • (A+B)) ∧ ∃ b : ℝ, B = b • (A+B)

theorem ContactAlternative.swap (alt : ContactAlternative A B) : ContactAlternative B A := by
  unfold ContactAlternative
  rw [add_comm B A]
  exact fun h => (alt h).symm

theorem ContactAlternative.spread (alt : ContactAlternative A B) (ne : (A+B).Nonempty)
    (nz : A ≠ 0) (f : FiniteHull A) : FiniteHull (A+B) := by
  by_contra bad
  obtain ⟨s,eq⟩ := (alt bad).1
  have n : s ≠ 0 := by
    rintro rfl
    exact nz (eq.trans (zero_smul_set ne))
  apply bad
  have h := f.smul (s := s⁻¹)
  rwa [eq,inv_smul_smul₀ n] at h

end Matheron.Boundary
