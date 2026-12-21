import TangentRows

/-! A single segment, chosen before the ambient bodies or the Laplace
coefficients, suffices when the two coefficient pairs are proportional. -/
open Set Filter Matheron.Liu
noncomputable section
namespace Matheron.Contact
open Tangential

theorem ChordSides.one_segment (d : ChordSides) {C α u a : ℝ}
    (pc : 0 < C) (hα : α ∈ Ioo (0:ℝ) 1)
    (env : ∀ s > 0, d.left s + d.right s ≤ C * max 1 (s ^ α))
    (hu : u ∈ Ioc (0:ℝ) 1) (bend : u*(d.left 1+d.right 1) < d.left u+d.right u)
    (ha : 0 < a) (hlt : a < 1) :
    ∃ t : ℝ, ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
      [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
      {K L : Set X} {ρ : ℂ} {N : NormalSweep K E ρ} {F : CapFrame X}
      {f g : (X →L[ℝ] ℂ) → ℂ} {p q r s : ℂ},
      Body K → Body L → Factorization K L f g → p ≠ 0 → s ≠ 0 → p*r = q*s →
      CapApproximation F N L d a t p q r s → ∀ᶠ j in atTop, g (F.seed j) ≠ 0 := by
  let phase := d.closedPhase (d.graph_growth pc hα env) hu bend
  have one := phase.supported.improper zero_lt_one
  have small := phase.supported.improper ha
  have hA := d.graph_nonzero phase hu bend one
  obtain ⟨t,_,test⟩ := phase.test_segment ha hlt one small hA
  refine ⟨t,?_⟩
  intro E _ _ X _ _ _ _ _ K L ρ N F f g p q r s hK hL fact hp hs bal D
  by_contra often
  have zero : ∃ᶠ j in atTop, g (F.seed j) = 0 := often
  exact test ρ p q r s hp hs bal ((D.limits phase ha one small).endRows hK hL fact zero)

end Matheron.Contact
