import FourierSamples

/-! The two rows can be obtained from joint limits of the actual
normalized transforms. The same second Liu factor works on all paths. -/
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
local notation "V" => X →L[ℝ] ℂ

/-- The two vectors are the origins removed from K and L before
reflecting L. Directions use mathlib Fourier coordinates. -/
structure CapFrame (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  seed : ℕ → (X →L[ℝ] ℂ)
  first : ℕ → X
  second : ℕ → X
  tangent : ℕ → X

variable {ρ : ℂ} {N : NormalSweep K E ρ} {F : CapFrame X}

def CapFrame.argument (F : CapFrame X) (N : NormalSweep K E ρ) (dir : ℕ → X)
    (j : ℕ) (u : I) (z : ℂ) : V :=
  F.seed j + (u:ℝ) • point (dir j) 0 - (z / (N.width j:ℂ)) • axis (N.normal j)

def CapFrame.pair (F : CapFrame X) (N : NormalSweep K E ρ) (L : Set X) (j : ℕ) (v : V) :
    ℂ × ℂ :=
  (Complex.I * N.scale j * Complex.exp (-v (F.first j)) * exponentialTransform K v,
   Complex.I * N.scale j * Complex.exp (v (F.second j)) * exponentialTransform L (-v))

def CapLimits (F : CapFrame X) (N : NormalSweep K E ρ) (L : Set X)
    (dir : ℕ → X) (p q r s a b : I → ℂ) : Prop :=
  TendstoLocallyUniformly
    (fun j t => F.pair N L j (F.argument N dir j t.1 t.2))
    (rows (fun u => p u * a u) (fun u => ρ * q u * conj (b u))
      (fun u => s u * b u) (fun u => ρ * r u * conj (a u))) atTop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem CapLimits.endRows {dir : ℕ → X} {p q r s a b : I → ℂ} {f g : (X →L[ℝ] ℂ) → ℂ}
    (limits : CapLimits F N L dir p q r s a b) (hK : Body K) (hL : Body L)
    (fact : Factorization K L f g) (zero : ∃ᶠ j in atTop, g (F.seed j) = 0) :
    EndRows ρ p q r s a b := by
  have ct (j : ℕ) : Continuous (Function.uncurry (F.argument N dir j)) := by
    unfold Function.uncurry CapFrame.argument
    fun_prop
  have pair (j : ℕ) : Continuous (F.pair N L j) := by
    have ck := continuousOn_univ.mp (transform_entire hK).continuousOn
    have cl := continuousOn_univ.mp (transform_entire hL).continuousOn
    unfold CapFrame.pair
    fun_prop
  have cg := continuousOn_univ.mp fact.analyticB.continuousOn
  have dg : Differentiable ℂ g := fun x => (fact.analyticB x (mem_univ _)).differentiableAt
  have origin (j) : F.argument N dir j 0 0 = F.seed j := by
    apply ContinuousLinearMap.ext
    intro x
    simp [CapFrame.argument]
  unfold CapLimits at limits
  refine CommonRows.of_limits (g := fun j u z => g (F.argument N dir j u z))
    (fun j => cg.comp (ct j)) (fun j u => dg.comp (show Differentiable ℂ
      (F.argument N dir j u) by unfold CapFrame.argument; fun_prop))
    (zero.mono fun j hz => by simpa only [origin] using hz) ?_
    (limits.continuous (Eventually.of_forall (fun j => (pair j).comp (ct j))).frequently)
    (tendstoLocallyUniformly_iff_forall_isCompact.mp limits)
  intro j t hz
  simp [CapFrame.pair,fact.left,fact.right,hz]

def VerticalLimits (F : CapFrame X) (N : NormalSweep K E ρ) (L : Set X)
    (P Q R S : Set E) (a b : ℂ) (ξ : E) : Prop :=
  CapLimits F N L (fun _ => N.lift ξ)
    (fun u => sectionFourier P ((u:ℝ) • ξ)) (fun u => sectionFourier Q ((u:ℝ) • ξ))
    (fun u => sectionFourier R (-((u:ℝ) • ξ))) (fun u => sectionFourier S (-((u:ℝ) • ξ)))
    (fun _ => a) (fun _ => b)

def TangentLimits (F : CapFrame X) (N : NormalSweep K E ρ) (L : Set X)
    (P Q R S : Set E) (A B : ℝ → ℂ) (t : ℝ) : Prop :=
  CapLimits F N L (fun j => t • F.tangent j)
    (fun _ => sectionFourier P 0) (fun _ => sectionFourier Q 0)
    (fun _ => sectionFourier R 0) (fun _ => sectionFourier S 0)
    (fun u => A ((u:ℝ)*t)) (fun u => B ((u:ℝ)*t))

end Matheron.Contact
