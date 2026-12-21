import JetBound
import RealRays

/-! Two horizontal directions suffice if the sets of common zeros
are finite for real shifts in an open set. The two open sets may be
disjoint. The degrees and the numbers of zeros need not be uniform. -/
open Set Filter Polynomial
open scoped Topology RealInnerProductSpace ComplexConjugate
noncomputable section
namespace Matheron.Liu
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
variable {f : V → ℂ} {i j : V} {d m : ℕ} {a : C(E,ℝ)} {K L : Set E}

/-- Interpolate in the first variable at fixed nodes, then restrict
each coefficient to the second line. -/
theorem Along.slope (hi : Along f i d) (hj : Along f j m) (v : V) (s : ℂ) :
    ∃ B : ℂ[X], ∀ z : ℂ, f (v + z • (i + s • j)) = B.eval z := by
  choose q _ hq using fun n : ℕ => hj.polynomial (v + (n:ℂ) • i)
  let N := Finset.range (d+1)
  refine ⟨∑ n ∈ N, (q n).comp (X * C s) * Lagrange.basis N (Nat.cast : ℕ → ℂ) n,fun z => ?_⟩
  obtain ⟨B,hB,e⟩ := hi.polynomial (v + (z*s) • j)
  have sm : B.degree < ↑N.card := by
    refine degree_le_natDegree.trans_lt ?_
    rw [show N = Finset.range (d+1) from rfl,Finset.card_range]
    exact_mod_cast Nat.lt_succ_of_le hB
  have inj : InjOn (Nat.cast : ℕ → ℂ) (N : Set ℕ) := Nat.cast_injective.injOn
  have interp := congrArg (eval z) (Lagrange.eq_interpolate inj sm)
  simp only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C] at interp
  rw [smul_add,smul_smul,add_comm (z • i),← add_assoc,e,interp,eval_finsetSum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [eval_mul,eval_comp,eval_mul,eval_X,eval_C,← hq,← e,add_right_comm]

theorem expansion_of_two (an : AnalyticOnNhd ℂ f univ)
    (hi : Along f i d) (hj : Along f j m)
    {H : Set V} (span : ∀ l ∈ H, ∃ s t : ℂ, l = s • i + t • j) : UniformExpansion f H := by
  apply uniform_line_expansion an
  refine .of_forall fun v _ => polynomial_of_slopes an v i j H span ?_
  intro count
  have few := count.preimage (f := Complex.ofReal) Complex.ofReal_injective
  exact not_countable_univ (α := ℝ) (few.mono fun s _ => hi.slope hj v s)

/-- Common zeros of the two physical transforms on one line. -/
def FiniteDirection (K L : Set E) (u : E) : Prop :=
  ∃ x : V, bar x = x ∧ ∀ᶠ v in 𝓝 x, bar v = v →
    Set.Finite {z : ℂ | exponentialTransform K (v + z • axis u) = 0 ∧
      exponentialTransform L (-(v + z • axis u)) = 0}

def TwoDirections (K L : Set E) (a : C(E,ℝ)) : Prop :=
  ∃ u ∈ (directions (summand a))ᗮ, ∃ w ∈ (directions (summand a))ᗮ,
    (∀ l ∈ horizontal a, ∃ s t : ℂ, l = s • axis u + t • axis w) ∧
      FiniteDirection K L u ∧ FiniteDirection K L w

variable {k : ℕ → ℕ} {p : E}

theorem FiniteDirection.along {u : E} (finite : FiniteDirection K L u)
    (hu : u ∈ (directions (summand a))ᗮ) (hp : p ∈ summand a)
    (ht : FiniteType f) (an : AnalyticOnNhd ℂ f univ)
    (herm : ∀ z, f (bar z) = conj (f z)) (sb : ShiftBound f)
    (hk : StrictMono k) (growth : CenteredGrowth f k a)
    (share : ∀ z, f z = 0 → exponentialTransform K z = 0 ∧ exponentialTransform L (-z) = 0) :
    ∃ n, Along (recentered f p) (axis u) n := by
  obtain ⟨x,real,neigh⟩ := finite
  let g := recentered f p
  let J (n : ℕ) (_ : Unit) := lineJet g n (axis u)
  have h : ∀ᶠ v in 𝓝 x, bar v = v → ∃ d : ℕ, ∀ n > d, ∀ j, J n j v = 0 := by
    filter_upwards [neigh] with v hv fixed
    let l := Complex.reCLM.comp v
    let y := (InnerProductSpace.toDual ℝ E).symm l
    have eq : v = axis y := by
      ext1 z
      change v z = (⟪(InnerProductSpace.toDual ℝ E).symm l,z⟫ : ℂ)
      rw [InnerProductSpace.toDual_symm_apply]
      exact (real_form fixed z).symm
    have fin : Set.Finite {z : ℂ | g (axis y + z • axis u) = 0} := by
      refine (hv fixed).subset fun z hz => share _ ?_
      rw [eq]
      exact (mul_eq_zero.mp hz).resolve_right (Complex.exp_ne_zero _)
    obtain ⟨B,e⟩ := centered_polynomial ht an herm sb hk growth hp y hu fin
    refine ⟨B.natDegree,fun n hn _ => ?_⟩
    change iteratedDeriv n (fun t : ℂ => recentered f p (v + t • axis u)) 0 = 0
    rw [eq]
    simp only [funext e,polynomial_jet,Polynomial.iterate_derivative_eq_zero hn,Polynomial.eval_zero]
  have ag := analytic_recentered an p
  obtain ⟨d,hd⟩ := uniform_degree_on_real_slice J (fun n _ => analytic_lineJet ag n (axis u)) real h
  exact ⟨d,fun v t => line_expansion ag (fun n hn => hd n hn () v) t⟩

theorem TwoDirections.expansion (test : TwoDirections K L a)
    (hp : p ∈ summand a) (ht : FiniteType f) (an : AnalyticOnNhd ℂ f univ)
    (herm : ∀ z, f (bar z) = conj (f z)) (sb : ShiftBound f)
    (hk : StrictMono k) (growth : CenteredGrowth f k a)
    (share : ∀ z, f z = 0 → exponentialTransform K z = 0 ∧ exponentialTransform L (-z) = 0) :
    UniformExpansion (recentered f p) (horizontal a) := by
  obtain ⟨u,hu,w,hw,span,l,r⟩ := test
  obtain ⟨_,i⟩ := l.along hu hp ht an herm sb hk growth share
  obtain ⟨_,j⟩ := r.along hw hp ht an herm sb hk growth share
  exact expansion_of_two (analytic_recentered an p) i j span

end Matheron.Liu
