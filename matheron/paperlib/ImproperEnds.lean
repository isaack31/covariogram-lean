import WindowCap
import OriginBend
import GraphGrowth

/-! The quantitative envelope and strict bend obtained from the two
chord sides suffice for the analytic part of cap exclusion. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact
open MeasureTheory Matheron.Liu

namespace ChordSides
variable (d : ChordSides) {u : ℝ}

theorem graph_nonzero (phase : ClosedPhase d.domain d.graph)
    (hu : u ∈ Ioc (0:ℝ) 1) (bend : u*(d.left 1+d.right 1) < d.left u+d.right u)
    {A : ℝ → ℂ} (one : ImproperProfile d.domain d.graph 1 A) : A 0 ≠ 0 := by
  let p := phase.supported
  have min : p.φ (p.atSlope 0) = 0 := by
    have h := p.support 0 0 d.minimum.1
    change 0 * (0-p.atSlope 0) ≤ d.graph 0 - d.graph (p.atSlope 0) at h
    change d.graph (p.atSlope 0) = 0
    linarith only [h,d.minimum.2,d.nonneg (p.atSlope 0)]
  rw [one.unique (p.improper zero_lt_one)]
  apply p.nonzero_of_bend phase.supported_closed min hu
  change u * phaseLength d.domain d.graph 1 < phaseLength d.domain d.graph u
  rwa [d.length one_pos,d.length hu.1]

end ChordSides

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P Q R S : Set E}
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {K L : Set X}
    {f g : (X →L[ℝ] ℂ) → ℂ} {ρ : ℂ} {N : NormalSweep K E ρ} {F : CapFrame X}

/-- No uniform bound on chord width, no assumed nonvanishing at the origin
and no oscillation premise. All three cap limits still need proof. -/
theorem chord_cap_exclusion (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (fact : Factorization K L f g) (hP : Body P) (hQ : Body Q) (hS : Body S)
    (d : ChordSides) {C q u : ℝ} (pc : 0 < C) (hq : q ∈ Ioo (0:ℝ) 1)
    (env : ∀ s > 0, d.left s + d.right s ≤ C * max 1 (s ^ q))
    (hu : u ∈ Ioc (0:ℝ) 1) (bend : u*(d.left 1+d.right 1) < d.left u+d.right u)
    {A B : ℝ → ℂ} {a : ℝ} (ha : 0 < a) (hlt : a < 1)
    (one : ImproperProfile d.domain d.graph 1 A) (small : ImproperProfile d.domain d.graph a B)
    (vertical : ∀ᶠ ξ in 𝓝 (0:E), VerticalLimits F N L P Q R S (A 0) (B 0) ξ)
    (samples : ∀ᶠ ξ in 𝓝 (0:E), sampleRows N L P Q R S (A 0) (B 0) ξ)
    (tangent : ∀ t ∈ nonzeroArc A B, TangentLimits F N L P Q R S A B t) :
    ∀ᶠ j in atTop, g (F.seed j) ≠ 0 :=
  let phase := d.closedPhase (d.graph_growth pc hq env) hu bend
  improper_cap_exclusion hK hL eq fact hP hQ hS phase
    ha hlt one small (d.graph_nonzero phase hu bend one) vertical samples tangent

open scoped unitInterval

/-- The witness depends only on the two profiles. The constant coefficients
and the phase offset are chosen after the segment. -/
theorem ClosedPhase.test_segment {J : Set ℝ} {φ : ℝ → ℝ} {a : ℝ} {A B : ℝ → ℂ}
    (phase : ClosedPhase J φ) (ha : 0 < a) (hlt : a < 1)
    (one : ImproperProfile J φ 1 A) (small : ImproperProfile J φ a B) (hA : A 0 ≠ 0) :
    ∃ t ∈ insert 0 (nonzeroArc A B), ∀ ρ p q r s : ℂ, p ≠ 0 → s ≠ 0 → p*r = q*s →
      ¬ EndRows ρ (fun _ => p) (fun _ => q) (fun _ => r) (fun _ => s)
        (fun u => A ((u:ℝ)*t)) (fun u => B ((u:ℝ)*t)) := by
  by_cases hB : B 0 = 0
  · refine ⟨0,mem_insert _ _,fun _ _ _ _ _ hp _ _ rows => ?_⟩
    simp only [mul_zero] at rows
    exact (rows.leading hp hA).2 hB
  obtain ⟨t,ht,gap⟩ := phase.oscillation ha hlt one small hA hB
  refine ⟨t,mem_insert_of_mem _ ht,fun _ _ _ _ _ hp hs balance rows => ?_⟩
  have hq := (rows.leading hp (by simpa only [show ((0:I):ℝ) = 0 from rfl,zero_mul]
    using hA)).1.2
  have e := EndRows.segment_det rows hp hq (phase.continuous_profile zero_lt_one one)
    (phase.continuous_profile ha small) hA hB ht 1
  simp only [show ((1:I):ℝ) = 1 from rfl,one_mul,balance] at e
  have sq := mul_left_cancel₀ (mul_ne_zero hq hs) e
  apply gap
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact_mod_cast sq

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For aligned contact coefficients the tangential limits alone suffice.
The test at zero is included even if the common nonzero component is empty. -/
theorem balanced_cap_exclusion (hK : Body K) (hL : Body L) (fact : Factorization K L f g)
    (d : ChordSides) {C α u : ℝ} (pc : 0 < C) (hα : α ∈ Ioo (0:ℝ) 1)
    (env : ∀ s > 0, d.left s + d.right s ≤ C * max 1 (s ^ α))
    (hu : u ∈ Ioc (0:ℝ) 1) (bend : u*(d.left 1+d.right 1) < d.left u+d.right u)
    {A B : ℝ → ℂ} {a : ℝ} (ha : 0 < a) (hlt : a < 1)
    (one : ImproperProfile d.domain d.graph 1 A) (small : ImproperProfile d.domain d.graph a B)
    {p q r s : ℂ} (hp : p ≠ 0) (hs : s ≠ 0) (balance : p*r = q*s)
    (tangent : ∀ t ∈ insert 0 (nonzeroArc A B),
      CapLimits F N L (fun j => t • F.tangent j)
        (fun _ => p) (fun _ => q) (fun _ => r) (fun _ => s)
        (fun u => A ((u:ℝ)*t)) (fun u => B ((u:ℝ)*t))) :
    ∀ᶠ j in atTop, g (F.seed j) ≠ 0 := by
  by_contra often
  have zero : ∃ᶠ j in atTop, g (F.seed j) = 0 := often
  let phase := d.closedPhase (d.graph_growth pc hα env) hu bend
  have hA := d.graph_nonzero phase hu bend one
  obtain ⟨t,ht,test⟩ := phase.test_segment ha hlt one small hA
  exact test ρ p q r s hp hs balance ((tangent t ht).endRows hK hL fact zero)

end Matheron.Contact
