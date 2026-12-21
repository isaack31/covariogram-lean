import PhysicalSweep
import OneSegment
import TransformCoordinates

/-! A one-segment exclusion for aligned endpoint fibres with real tilts.
The balance of the four coefficients follows from a common translation.
The complex offset is recovered from the amplitude and the sweep phase. -/
open Set MeasureTheory Filter Matheron.Liu Matheron.Contact.Oscillation
open scoped Topology RealInnerProductSpace ComplexConjugate
noncomputable section
namespace Matheron.Contact
open Tangential

local notation "Y" => EuclideanSpace ℝ (Fin 4)

theorem aligned_weights {P Q : Set Y} (hP : Body P) (kQ : IsCompact Q)
    (v c : Y) {U V : ℂ} (nz : U ≠ 0) :
    let Z := fun T : Set Y => Fibre.laplace T (axis v)
    let p := U * Z P
    let q := V * Z Q
    let s := U * Z ((fun y => y-c) '' P)
    let r := V * Z ((fun y => y-c) '' Q)
    p ≠ 0 ∧ s ≠ 0 ∧ p*r = q*s := by
  have hp : Fibre.laplace P (axis v) = (Matheron.laplace P v : ℂ) := by
    unfold Fibre.laplace Matheron.laplace
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall fun x => (Complex.ofReal_exp ⟪v,x⟫).symm)
  have ne : Fibre.laplace P (axis v) ≠ 0 := by
    rw [hp]
    exact Complex.ofReal_ne_zero.mpr (hP.laplace_pos v).ne'
  dsimp only
  rw [Fibre.translate_laplace hP.compact,Fibre.translate_laplace kQ]
  exact ⟨mul_ne_zero nz ne,mul_ne_zero nz (mul_ne_zero (Complex.exp_ne_zero _) ne),by ring⟩

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {K : Set X} {ρ : ℂ}

theorem NormalSweep.offset_limit {amp : ℕ → ℝ} (N : NormalSweep K Y ρ)
    (limit : Tendsto amp atTop (𝓝 ‖ρ‖)) :
    Tendsto (fun j => (amp j:ℂ) * E (N.rate j * N.width j)) atTop (𝓝 ρ) := by
  have eq : (‖ρ‖:ℂ) * (ρ / (‖ρ‖:ℂ)) = ρ := by
    by_cases h : ρ = 0
    · simp [h]
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))
  have a := (Complex.continuous_ofReal.continuousAt.tendsto.comp limit).mul N.phase
  simpa only [Function.comp_def,E,neg_mul,eq] using a

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

def AlignedData {K : Set X} {ρ : ℂ} (F : CapFrame X) (N : NormalSweep K Y ρ) (L : Set X)
    (d : ChordSides) (a t : ℝ) : Prop :=
  ∃ (P Q : Set Y) (v c : Y) (U V : ℂ) (δ amp : ℕ → ℝ) (D G : Ends),
    Body P ∧ IsCompact Q ∧ U ≠ 0 ∧
    Tendsto δ atTop (𝓝 0) ∧ Tendsto amp atTop (𝓝 ‖ρ‖) ∧
    SectionLimit d D.upper (U * Fibre.laplace P (axis v)) ∧
    SectionLimit d D.lower (conj (V * Fibre.laplace Q (axis v))) ∧
    SectionLimit d G.upper (U * Fibre.laplace ((fun y => y-c) '' P) (axis v)) ∧
    SectionLimit d G.lower (conj (V * Fibre.laplace ((fun y => y-c) '' Q) (axis v))) ∧
    (∀ y, PhysicalSweep F N L a t D G δ (fun j => (amp j:ℂ) * E (N.rate j * N.width j)) y)

/-- The four mean section limits and the physical charts are required for
just one segment. No balance identity or integral tail is supplied. -/
theorem ChordSides.aligned_sweep (d : ChordSides) {C α u a : ℝ}
    (pc : 0 < C) (hα : α ∈ Ioo (0:ℝ) 1)
    (env : ∀ s > 0, d.left s + d.right s ≤ C * max 1 (s ^ α))
    (hu : u ∈ Ioc (0:ℝ) 1) (bend : u*(d.left 1+d.right 1) < d.left u+d.right u)
    (ha : 0 < a) (hlt : a < 1) :
    ∃ t : ℝ, ∀ {K L : Set X} {ρ : ℂ} {N : NormalSweep K Y ρ} {F : CapFrame X}
      {f g : (X →L[ℝ] ℂ) → ℂ}, Body K → Body L → Factorization K L f g →
      AlignedData F N L d a t →
      ∀ᶠ j in atTop, g (F.seed j) ≠ 0 := by
  obtain ⟨t,test⟩ := d.one_segment pc hα env hu bend ha hlt
  refine ⟨t,?_⟩
  rintro K L ρ N F f g hK hL fact ⟨P,Q,v,c,U,V,δ,amp,D,G,hP,kQ,nz,hδ,limit,top,bot,rtop,rbot,charts⟩
  obtain ⟨hp,hs,bal⟩ := aligned_weights hP kQ v c (V := V) nz
  exact test hK hL fact hp hs bal
    (physicalApproximation ha hδ (N.offset_limit limit) top bot rtop rbot charts)

end Matheron.Contact
