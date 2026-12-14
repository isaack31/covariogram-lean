import SelectedSix
import GenericFamily
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.TaylorSeries

open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Liu

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "V" => (E →L[ℝ] ℂ)

section
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- Derivative at zero on the complex line through v with direction i. -/
def lineJet (g : D → ℂ) (k : ℕ) (i v : D) : ℂ :=
  iteratedDeriv k (fun t : ℂ => g (v + t • i)) 0

theorem analytic_lineJet {g : D → ℂ} (hg : AnalyticOnNhd ℂ g univ) (k : ℕ) (i : D) :
    AnalyticOnNhd ℂ (lineJet g k i) univ := by
  induction k generalizing g with
  | zero =>
    have e : lineJet g 0 i = g := by funext v; simp [lineJet]
    rwa [e]
  | succ k ih =>
    let h : D → ℂ := fun v => fderiv ℂ g v i
    have hh : AnalyticOnNhd ℂ h univ :=
      (ContinuousLinearMap.apply ℂ ℂ i).comp_analyticOnNhd hg.fderiv
    have eq : lineJet g (k+1) i = lineJet h k i := by
      funext v
      have e : deriv (fun t : ℂ => g (v + t • i)) = fun t : ℂ => h (v + t • i) := by
        funext t
        have d : HasDerivAt (fun z : ℂ => v + z • i) i t := by
          simpa only [one_smul] using ((hasDerivAt_id' t).smul_const i).const_add v
        exact ((hg _ (mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt t d).deriv
      rw [lineJet,iteratedDeriv_succ',e,lineJet]
    rw [eq]
    exact ih hh

end

theorem polynomial_jet (p : Polynomial ℂ) (k : ℕ) :
    iteratedDeriv k (fun t => p.eval t) = fun t => (Polynomial.derivative^[k] p).eval t := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    have e : deriv (fun t => p.eval t) = fun t => p.derivative.eval t := by
      funext t
      exact p.deriv
    rw [iteratedDeriv_succ',e,ih]
    funext t
    rw [Function.iterate_succ_apply]

variable [FiniteDimensional ℝ E]

/-- A common degree on a neighbourhood in the real slice gives a global
degree. The local bound may depend on the real shift. No countability
hypothesis is needed on the directions within one degree. -/
theorem uniform_degree_on_real_slice {ι : Type*} (f : ℕ → ι → V → ℂ)
    (ent : ∀ k i, AnalyticOnNhd ℂ (f k i) univ)
    {u : V} (hu : bar u = u)
    (fin : ∀ᶠ v in 𝓝 u, bar v = v → ∃ d : ℕ, ∀ k > d, ∀ i, f k i v = 0) :
    ∃ d : ℕ, ∀ k > d, ∀ i v, f k i v = 0 := by
  by_contra! bad
  let s (d : ℕ) : Set V := {v | ∃ k > d, ∃ i, f k i v ≠ 0}
  have off (d : ℕ) : OffZeros (s d) := by
    obtain ⟨k,hk,i,w,hw⟩ := bad d
    intro x
    refine ⟨f k i,ent k i x (mem_univ _),?_,
      Eventually.of_forall fun y hy => ⟨k,hk,i,hy⟩⟩
    intro hn
    have z : f k i =ᶠ[𝓝 x] fun _ => 0 := hn.mono fun _ hy => not_not.mp hy
    exact hw (congrFun ((ent k i).eq_of_eventuallyEq analyticOnNhd_const z) w)
  obtain ⟨S,hS,sub⟩ := generic_of_offZeros off
  obtain ⟨v,⟨hv,real⟩,bounded⟩ :=
    ((mem_closure_iff_frequently.mp (hS.real_dense u hu)).and_eventually fin).exists
  obtain ⟨d,bound⟩ := bounded real
  obtain ⟨k,hk,i,nz⟩ := mem_iInter.mp (sub hv) d
  exact nz (bound k hk i)

/-- The horizontal directions annihilate all differences of the summand. -/
def horizontal (a : C(E,ℝ)) : Set V :=
  {i | ∀ w ∈ directions (summand a), i w = 0}

def PolynomialAtShift (g : V → ℂ) (H : Set V) (v : V) : Prop :=
  ∃ d : ℕ, ∀ i ∈ H, ∃ p : Polynomial ℂ, p.natDegree ≤ d ∧ ∀ t : ℂ, g (v + t • i) = p.eval t

def LocalPolynomials (g : V → ℂ) (H : Set V) : Prop :=
  ∀ᶠ v in 𝓝 (0 : V), bar v = v → PolynomialAtShift g H v

def UniformExpansion (g : V → ℂ) (H : Set V) : Prop :=
  ∃ d : ℕ, ∀ i ∈ H, ∀ (v : V) (t : ℂ), g (v + t • i) =
    ∑ k ∈ Finset.range (d+1), (k.factorial : ℂ)⁻¹ * lineJet g k i v * t^k

omit [FiniteDimensional ℝ E] in
theorem line_expansion {g : V → ℂ} (hg : AnalyticOnNhd ℂ g univ)
    {i v : V} {d : ℕ} (vanish : ∀ k > d, lineJet g k i v = 0) (t : ℂ) :
    g (v + t • i) = ∑ k ∈ Finset.range (d+1),
      (k.factorial : ℂ)⁻¹ * lineJet g k i v * t^k := by
  have dg : Differentiable ℂ g := fun x => (hg x (mem_univ _)).differentiableAt
  have ent : Differentiable ℂ (fun z : ℂ => g (v + z • i)) :=
    dg.comp (by fun_prop : Differentiable ℂ (fun z : ℂ => v + z • i))
  have taylor := Complex.taylorSeries_eq_of_entire' 0 t ent
  simp only [sub_zero] at taylor
  refine taylor.symm.trans (tsum_eq_sum (s := Finset.range (d+1)) ?_)
  intro k hk
  have z := vanish k (by rw [Finset.mem_range] at hk; omega)
  change (k.factorial : ℂ)⁻¹ * lineJet g k i v * t^k = 0
  rw [z,mul_zero,zero_mul]

/-- Last step of Theorem 56. This starts with actual line polynomials
at small real shifts, not with a global bound on their coefficients. -/
theorem uniform_line_expansion {g : V → ℂ} (hg : AnalyticOnNhd ℂ g univ)
    {H : Set V} (near : LocalPolynomials g H) : UniformExpansion g H := by
  let f (k : ℕ) (i : H) := lineJet g k i.val
  have fin : ∀ᶠ v in 𝓝 (0 : V), bar v = v → ∃ d : ℕ, ∀ k > d, ∀ i : H, f k i v = 0 := by
    filter_upwards [near] with v hv real
    obtain ⟨d,hd⟩ := hv real
    refine ⟨d,?_⟩
    intro k hk i
    obtain ⟨p,hp,e⟩ := hd _ i.property
    change iteratedDeriv k (fun t : ℂ => g (v + t • i.val)) 0 = 0
    simp only [funext e,polynomial_jet,Polynomial.iterate_derivative_eq_zero (hp.trans_lt hk),
      Polynomial.eval_zero]
  have zero : bar (0 : V) = 0 := by ext1 x; simp [bar_apply]
  obtain ⟨d,hd⟩ := uniform_degree_on_real_slice f (fun k i => analytic_lineJet hg k i.val) zero fin
  refine ⟨d,?_⟩
  intro i hi v t
  exact line_expansion hg (fun k hk => hd k hk ⟨i,hi⟩ v) t

end Matheron.Liu
