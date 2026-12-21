import ConvexOscillation
import CapRows
import ComponentRows

/-! Two-end exclusion from convex phase data, allowing an unbounded
effective domain. The assumptions on the cap limits remain explicit. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact
open MeasureTheory Matheron.Liu

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P Q R S : Set E}
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {K L : Set X}
    {f g : (X →L[ℝ] ℂ) → ℂ} {ρ : ℂ} {N : NormalSweep K E ρ} {F : CapFrame X}

theorem improper_cap_exclusion (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (fact : Factorization K L f g) (hP : Body P) (hQ : Body Q) (hS : Body S)
    {J : Set ℝ} {φ : ℝ → ℝ} (phase : ClosedPhase J φ)
    {A B : ℝ → ℂ} {a : ℝ} (ha : 0 < a) (hlt : a < 1)
    (one : ImproperProfile J φ 1 A) (small : ImproperProfile J φ a B) (hA : A 0 ≠ 0)
    (vertical : ∀ᶠ ξ in 𝓝 (0:E), VerticalLimits F N L P Q R S (A 0) (B 0) ξ)
    (samples : ∀ᶠ ξ in 𝓝 (0:E), sampleRows N L P Q R S (A 0) (B 0) ξ)
    (tangent : ∀ t ∈ nonzeroArc A B, TangentLimits F N L P Q R S A B t) :
    ∀ᶠ j in atTop, g (F.seed j) ≠ 0 := by
  by_contra often
  have zero : ∃ᶠ j in atTop, g (F.seed j) = 0 := often
  have rows : ∀ᶠ ξ in 𝓝 (0:E), verticalRows P Q R S ρ (A 0) (B 0) ξ :=
    vertical.mono fun _ lim => CapLimits.endRows lim hK hL fact zero
  have e := (vertical_spectrum hK hL eq hP hQ hS hA rows samples).1
  have hB := norm_ne_zero_iff.mp (e ▸ (norm_ne_zero_iff.mpr hA) : ‖B 0‖ ≠ 0)
  obtain ⟨t,ht,gap⟩ := phase.oscillation ha hlt one small hA hB
  exact gap (tangent_modulus hP hQ hS (phase.continuous_profile zero_lt_one one)
    (phase.continuous_profile ha small) hA e ht
    (CapLimits.endRows (tangent t ht) hK hL fact zero))

end Matheron.Contact
