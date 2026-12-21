import FourierSamples
import Mathlib.Analysis.Convex.Topology

/-! Compare the two end profiles on the connected component through zero.
The path parameter is real. Only the normal displacement is complex. -/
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

def nonzeroArc (A B : ℝ → ℂ) : Set ℝ :=
  connectedComponentIn {t | A t ≠ 0 ∧ B t ≠ 0} 0

def tangentRows (P Q R S : Set E) (ρ : ℂ) (A B : ℝ → ℂ) (t : ℝ) : Prop :=
  EndRows ρ (fun _ => sectionFourier P 0) (fun _ => sectionFourier Q 0)
    (fun _ => sectionFourier R 0) (fun _ => sectionFourier S 0)
    (fun u => A ((u:ℝ)*t)) (fun u => B ((u:ℝ)*t))

theorem tangentRows.shorten {A B : ℝ → ℂ} {ρ : ℂ} {r : ℝ}
    (h : tangentRows P Q R S ρ A B r) (v : I) :
    tangentRows P Q R S ρ A B ((v:ℝ)*r) := by
  have sub := CommonRows.reparam h (γ := fun u => u*v)
    (continuous_id.mul continuous_const) (zero_mul v)
  unfold tangentRows EndRows
  simpa only [Function.comp_def,show ∀ u : I, ((u*v : I) : ℝ) = (u:ℝ)*(v:ℝ) from fun _ => rfl,
    mul_assoc] using sub

/-- Along a segment in the component, a common zero branch forces the
same determinant identity for arbitrary constant contact coefficients. -/
theorem EndRows.segment_det {ρ p q r s : ℂ} {A B : ℝ → ℂ} {t : ℝ}
    (rows : EndRows ρ (fun _ => p) (fun _ => q) (fun _ => r) (fun _ => s)
      (fun u => A ((u:ℝ)*t)) (fun u => B ((u:ℝ)*t)))
    (hp : p ≠ 0) (hq : q ≠ 0) (ca : Continuous A) (cb : Continuous B)
    (ha : A 0 ≠ 0) (hb : B 0 ≠ 0) (ht : t ∈ nonzeroArc A B) (u : I) :
    p * r * (‖A ((u:ℝ)*t)‖ : ℂ)^2 = q * s * (‖B ((u:ℝ)*t)‖ : ℂ)^2 := by
  have start : (0:ℝ) ∈ nonzeroArc A B := mem_connectedComponentIn ⟨ha,hb⟩
  have cv : Convex ℝ (nonzeroArc A B) := isPreconnected_connectedComponentIn.convex
  have live (u : I) : A ((u:ℝ)*t) ≠ 0 ∧ B ((u:ℝ)*t) ≠ 0 := by
    apply connectedComponentIn_subset {x | A x ≠ 0 ∧ B x ≠ 0} 0
    simpa only [nonzeroArc,smul_eq_mul,mul_zero,zero_add] using cv start ht (sub_nonneg.mpr u.2.2)
      u.2.1 (sub_add_cancel 1 (u:ℝ))
  have line : Continuous (fun u : I => (u:ℝ)*t) := continuous_subtype_val.mul continuous_const
  exact EndRows.det rows continuous_const continuous_const (ca.comp line)
    (cb.comp line) (fun _ => hp) (fun _ => hq) (fun v => (live v).1) (fun v => (live v).2) u

/-- Once equality at the origin has been obtained from the vertical tests,
the determinant propagates it to every point of the same component. -/
theorem tangent_modulus (hP : Body P) (hQ : Body Q) (hS : Body S)
    {ρ : ℂ} {A B : ℝ → ℂ} (ca : Continuous A) (cb : Continuous B)
    (ha : A 0 ≠ 0) (e : ‖A 0‖ = ‖B 0‖)
    {t : ℝ} (ht : t ∈ nonzeroArc A B) (tangent : tangentRows P Q R S ρ A B t) :
    ‖A t‖ = ‖B t‖ := by
  have hb : B 0 ≠ 0 := norm_ne_zero_iff.mp (e ▸ (norm_ne_zero_iff.mpr ha))
  have d := EndRows.segment_det tangent (section_nonzero hP) (section_nonzero hQ) ca cb ha hb ht
  have f := d 0
  have g := d 1
  simp only [show ((0:I):ℝ) = 0 from rfl,zero_mul,← e] at f
  simp only [show ((1:I):ℝ) = 1 from rfl,one_mul] at g
  have prod := mul_right_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr ha))) f
  rw [prod] at g
  have sq := mul_left_cancel₀ (mul_ne_zero (section_nonzero hQ) (section_nonzero hS)) g
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact_mod_cast sq

/-- One Fourier test and the common zero families are incompatible with
an oscillation gap. No real-tilt identity between four sections is assumed. -/
theorem two_end_obstruction (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (hP : Body P) (hQ : Body Q) (hS : Body S)
    {ρ : ℂ} {A B : ℝ → ℂ} (ca : Continuous A) (cb : Continuous B) (ha : A 0 ≠ 0)
    (rows : ∀ᶠ ξ in 𝓝 (0:E), verticalRows P Q R S ρ (A 0) (B 0) ξ)
    {N : NormalSweep K E ρ}
    (samples : ∀ᶠ ξ in 𝓝 (0:E), sampleRows N L P Q R S (A 0) (B 0) ξ)
    (tangent : ∀ t ∈ nonzeroArc A B, tangentRows P Q R S ρ A B t)
    (osc : ¬ ∀ t ∈ nonzeroArc A B, ‖A t‖ = ‖B t‖) : False := by
  have e := (vertical_spectrum hK hL eq hP hQ hS ha rows samples).1
  exact osc (fun t ht => tangent_modulus hP hQ hS ca cb ha e ht (tangent t ht))

end Matheron.Contact
