import BoundedEnds
import CapRows
import ProfileGraph

/-! A zero exclusion for the second Liu factor, conditional on the
two-end transform asymptotics. No oscillation or zero propagation
assumption is needed for bounded limiting chords. -/
open Set Filter MeasureTheory Matheron.Liu
open scoped FourierTransform ComplexConjugate Topology
noncomputable section
namespace Matheron.Contact
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P Q R S : Set E}
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {K L : Set X}
open scoped unitInterval

variable {f g : (X →L[ℝ] ℂ) → ℂ} {ρ : ℂ} {N : NormalSweep K E ρ} {F : CapFrame X}

/-- This conclusion applies to the actual arguments of the second factor.
The three analytic inputs are local uniform limits along the vertical
segments, one Fourier sample, and one nontrivial tangential segment. -/
theorem bounded_cap_exclusion (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (fact : Factorization K L f g) (hP : Body P) (hQ : Body Q) (hS : Body S)
    {J : Set ℝ} {φ : ℝ → ℝ} (h : BoundedPhase J φ) {a r : ℝ}
    (ha : 0 < a) (small : a < 1) (hr : 0 < r)
    (vertical : ∀ᶠ ξ in 𝓝 (0:E), VerticalLimits F N L P Q R S
      (profileWave J φ 1 0) (profileWave J φ a 0) ξ)
    (samples : ∀ᶠ ξ in 𝓝 (0:E), sampleRows N L P Q R S
      (profileWave J φ 1 0) (profileWave J φ a 0) ξ)
    (tangent : TangentLimits F N L P Q R S (profileWave J φ 1) (profileWave J φ a) r) :
    ∀ᶠ j in atTop, g (F.seed j) ≠ 0 := by
  by_contra often
  have zero : ∃ᶠ j in atTop, g (F.seed j) = 0 := often
  exact bounded_end_obstruction hK hL eq hP hQ hS h ha small
    (vertical.mono fun _ lim => CapLimits.endRows lim hK hL fact zero)
    samples hr (CapLimits.endRows tangent hK hL fact zero)

/-- When the lower cap has disappeared, a nonzero upper amplitude at
the starting point suffices. No Fourier test or tangent limit is needed. -/
theorem single_cap_exclusion (hK : Body K) (hL : Body L) (fact : Factorization K L f g)
    (hP : Body P) {a : ℂ} (ha : a ≠ 0)
    (vertical : VerticalLimits F N L P Q R S a 0 0) :
    ∀ᶠ j in atTop, g (F.seed j) ≠ 0 := by
  by_contra often
  have v := CapLimits.endRows vertical hK hL fact often
  exact (v.leading (by simpa using section_nonzero hP) ha).2 rfl

end Matheron.Contact
