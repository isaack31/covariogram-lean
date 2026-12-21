import HorizontalJets
import FiniteRays
import PolePotential
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Algebra.Polynomial.BigOperators

/-! The common degree is deduced twice. First use the isolated zeros
theorem in the complex slope variable at a fixed real shift. Then use
the real slice and analytic continuation for all shifts together. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology ComplexConjugate RealInnerProductSpace
noncomputable section
namespace Matheron.Liu

theorem uniform_slope_degree {f : ℕ → ℂ → ℂ}
    (ent : ∀ k, AnalyticOnNhd ℂ (f k) univ)
    (many : ¬ Set.Countable {z : ℂ | ∃ d : ℕ, ∀ k > d, f k z = 0}) :
    ∃ d : ℕ, ∀ k > d, ∀ z, f k z = 0 := by
  by_contra! bad
  apply many
  let S (d : ℕ) : Set ℂ := {z | ∀ k > d, f k z = 0}
  have c (d : ℕ) : (S d).Countable := by
    obtain ⟨k,hk,z,hz⟩ := bad d
    rcases (ent k).eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h | h
    · exact (hz (h (mem_univ z))).elim
    have hc : {w | f k w = 0}ᶜ ∈ Filter.codiscrete ℂ := h
    exact ((HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
      (compl_mem_codiscrete_iff.mp hc).2).mono fun w hw => hw k hk
  exact (Set.countable_iUnion c).mono fun z hz => Set.mem_iUnion.mpr hz

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "V" => (E →L[ℝ] ℂ)

/-- Uniform affine growth of disk counts on bounded families of directions.
The intercept is needed because the shift need not be zero. -/
theorem FiniteType.shifted_growth {g : V → ℂ} (ht : FiniteType g)
    (an : AnalyticOnNhd ℂ g univ) (v : V) (nv : g v ≠ 0) {D : ℝ} (hd : 0 ≤ D) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ r : ℝ, 0 < r → ∀ u : V, ‖u‖ ≤ D →
      (↑(∑ᶠ z, MeromorphicOn.divisor (fun t : ℂ => g (v + t • u) / g v)
        (Metric.closedBall 0 r) z) : ℝ) ≤ a + b*r := by
  obtain ⟨A,R,ha,hr,bound⟩ := ht
  let H := max 1 (A * Real.exp (R * ‖v‖) / ‖g v‖)
  let P := 2*R*D
  have one : 1 ≤ H := le_max_left _ _
  have nz : 0 < H := zero_lt_one.trans_le one
  have pn : 0 ≤ P := by unfold P; positivity
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.log H / Real.log 2,P / Real.log 2,
    div_nonneg (Real.log_nonneg one) log2.le,div_nonneg pn log2.le,?_⟩
  intro r pos u hu
  let M := H * Real.exp (P*r)
  have cone : 1 ≤ M := one_le_mul_of_one_le_of_one_le one
    (Real.one_le_exp_iff.mpr (mul_nonneg pn pos.le))
  have hi : A * Real.exp (R * (‖v‖ + 2*r*D)) / ‖g v‖ ≤ M := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_max_right 1 _)
      (Real.exp_pos (P*r)).le)
    rw [show R * (‖v‖ + 2*r*D) = R*‖v‖ + P*r by unfold P;ring,Real.exp_add]
    ring
  let F := fun t : ℂ => g (v + t • u) / g v
  have ray : Ray F := FiniteType.shifted_ray ⟨A,R,ha,hr,bound⟩ an v u nv
  have p2 : 0 < 2*r := by positivity
  have cnt := AnalyticOnNhd.sum_divisor_le (f := F) (c := 0)
    (r := r) (R := 2*r) (M := M)
    (by simpa [abs_of_pos pos]) (by rw [abs_of_pos p2,abs_of_pos pos]; linarith)
    cone (fun z _ => ray.entire.analyticAt z) (by rw [ray.at_zero]; norm_num)
    (fun z hz => by
      rw [Metric.mem_sphere,dist_zero_right,abs_of_pos p2] at hz
      unfold F
      rw [norm_div]
      refine le_trans (div_le_div_of_nonneg_right ((bound _).trans ?_) (norm_nonneg _)) hi
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hr)) ha
      rw [norm_smul,hz]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hu p2.le))
  rw [abs_of_pos pos,ray.at_zero,norm_one,div_one,mul_div_cancel_right₀ _ pos.ne'] at cnt
  refine cnt.trans_eq ?_
  unfold M
  rw [Real.log_mul nz.ne' (Real.exp_pos _).ne',Real.log_exp]
  ring

/-- Uniform initial Jensen bound for normalized shifted factors on bounded
families of directions. Zeros are counted with multiplicity. -/
theorem FiniteType.shifted_count {g : V → ℂ} (ht : FiniteType g)
    (an : AnalyticOnNhd ℂ g univ) (v : V) (nv : g v ≠ 0) (D : ℝ) {r : ℝ} (pos : 0 < r) :
    ∃ B : ℝ, ∀ u : V, ‖u‖ ≤ D →
      (↑(∑ᶠ z, MeromorphicOn.divisor (fun t : ℂ => g (v + t • u) / g v)
        (Metric.closedBall 0 r) z) : ℝ) ≤ B := by
  obtain ⟨a,b,_,_,bound⟩ := ht.shifted_growth an v nv (le_max_left 0 D)
  exact ⟨a+b*r,fun u hu => bound r pos u (hu.trans (le_max_right _ _))⟩

theorem analytic_direction_jet {g : V → ℂ} (hg : AnalyticOnNhd ℂ g univ)
    (k : ℕ) (u : V) :
    AnalyticOnNhd ℂ (fun i : V => lineJet g k i u) univ := by
  let F (z : ℂ × V) := g (u + z.1 • z.2)
  have hf : AnalyticOnNhd ℂ F univ := by
    intro z _
    have h : AnalyticAt ℂ (fun p : ℂ × V => u + p.1 • p.2) z := by fun_prop
    exact (hg _ (mem_univ _)).comp h
  have e : (fun i : V => lineJet g k i u) = fun i : V => lineJet F k (1,0) (0,i) := by
    funext i
    change iteratedDeriv k (fun t : ℂ => g (u + t • i)) 0 =
      iteratedDeriv k (fun t : ℂ => g (u + (0 + t * 1) • (i + t • (0 : V)))) 0
    have zero (t : ℂ) : t • (0 : V) = 0 := by
      ext1 x
      exact mul_zero t
    simp only [mul_one,zero_add,zero,add_zero]
  rw [e]
  intro i _
  have hx : AnalyticAt ℂ (fun y : V => ((0 : ℂ),y)) i := analyticAt_const.prod analyticAt_id
  exact ((analytic_lineJet hf k (1,0)) _ (mem_univ _)).comp hx

theorem lineJet_smul {g : V → ℂ} (hg : AnalyticOnNhd ℂ g univ)
    (k : ℕ) (u i : V) (c : ℂ) :
    lineJet g k (c • i) u = c ^ k * lineJet g k i u := by
  let f (z : ℂ) := g (u + z • i)
  have hf : AnalyticOnNhd ℂ f univ := by
    intro z _
    have h : AnalyticAt ℂ (fun t : ℂ => u + t • i) z :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    exact (hg _ (mem_univ _)).comp h
  have e : (fun t : ℂ => g (u + t • c • i)) = fun t : ℂ => f (c * t) := by
    funext t
    dsimp only [f]
    rw [smul_smul,mul_comm t c]
  unfold lineJet
  simp only [e,iteratedDeriv_comp_const_mul (n := k) hf.contDiff c,mul_zero]
  rfl

/-- Uncountably many polynomial rays are enough. Their degrees may vary
arbitrarily before applying the isolated zeros theorem. The vertical
direction, missing from the slope chart, is recovered by continuation. -/
theorem polynomial_of_slopes {g : V → ℂ} (hg : AnalyticOnNhd ℂ g univ)
    (v a b : V) (H : Set V) (span : ∀ i ∈ H, ∃ s t : ℂ, i = s • a + t • b)
    (many : ¬ Set.Countable {z : ℂ | ∃ p : Polynomial ℂ, ∀ t : ℂ,
      g (v + t • (a + z • b)) = p.eval t}) : PolynomialAtShift g H v := by
  let f (k : ℕ) (z : ℂ) := lineJet g k (a + z • b) v
  have ent (k : ℕ) : AnalyticOnNhd ℂ (f k) univ := by
    intro z _
    exact ((analytic_direction_jet hg k v) _ (mem_univ _)).comp
      (show AnalyticAt ℂ (fun t : ℂ => a + t • b) z from
        analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  obtain ⟨d,bound⟩ := uniform_slope_degree ent (by
    intro count
    apply many
    refine count.mono ?_
    rintro z ⟨p,hp⟩
    refine ⟨p.natDegree,fun k hk => ?_⟩
    unfold f lineJet
    simp only [funext hp,polynomial_jet,Polynomial.iterate_derivative_eq_zero hk,Polynomial.eval_zero])
  refine ⟨d,fun i hi => ?_⟩
  have vanish (k : ℕ) (hk : d < k) : lineJet g k i v = 0 := by
    obtain ⟨s,t,rfl⟩ := span i hi
    let F (w : ℂ) := lineJet g k (w • a + t • b) v
    have an : AnalyticOnNhd ℂ F univ := by
      intro z _
      exact ((analytic_direction_jet hg k v) _ (mem_univ _)).comp
        (show AnalyticAt ℂ (fun w : ℂ => w • a + t • b) z from
          (analyticAt_id.smul analyticAt_const).add analyticAt_const)
    have ev : ∀ᶠ w : ℂ in 𝓝[≠] 0, F w = 0 := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      have nz : w ≠ 0 := hw
      have eq : w • a + t • b = w • (a + (t/w) • b) := by
        rw [smul_add,smul_smul,mul_div_cancel₀ _ nz]
      have h : lineJet g k (a + (t/w) • b) v = 0 := bound k hk _
      unfold F
      rw [eq,lineJet_smul hg,h,mul_zero]
    exact congrFun (an.eq_of_frequently_eq analyticOnNhd_const ev.frequently) s
  let p (k : ℕ) : Polynomial ℂ :=
    Polynomial.C ((k.factorial : ℂ)⁻¹ * lineJet g k i v) * Polynomial.X ^ k
  refine ⟨∑ k ∈ Finset.range (d+1), p k,?_,fun t => ?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro k hk
    exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le k).trans
      (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
  · rw [line_expansion hg vanish t,Polynomial.eval_finsetSum]
    simp only [p,Polynomial.eval_C_mul,Polynomial.eval_pow,Polynomial.eval_X]

open Contact
variable {n : ℕ}
local notation "Space" => EuclideanSpace ℝ (Fin n)
local notation "Dual" => (Space →L[ℝ] ℂ)

/-- Geometric and potential-theoretic inputs at a fixed real shift.
The atomless probability lives on complex slopes and is carried by real
horizontal directions. The extra point in the pole space is infinity. -/
def RadialData (g : Dual → ℂ) (b : C(Space,ℝ)) (v : Dual) : Prop :=
  ∃ (y : Space) (l r : Dual) (μ : Measure ℂ) (ν : ℕ → Measure (ℂ ⊕ Unit))
    (a : ℕ → ℝ) (M : ℂ → ℕ → ℕ) (ε : ℝ) (c : ℕ) (C ρ : ℝ),
    v = axis y ∧
    (∀ i ∈ horizontal b, ∃ s t : ℂ, i = s • l + t • r) ∧
    IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧
    (∀ᵐ z ∂μ, ∃ u ∈ (directions (summand b))ᗮ, l + z • r = axis u) ∧
    0 < ε ∧ (∀ k, ν k univ = (k : ℝ≥0∞)) ∧ 0 < c ∧ 0 ≤ C ∧ 0 < ρ ∧
    ComparisonControl μ M ν c C ρ ∧
    ∀ᵐ z ∂μ, {t : ℂ | g (v + t • (l + z • r)) = 0}.Infinite →
      ∃ᶠ n : ℕ in atTop,
        (n:ℝ) < potential ν a ε z n (M z n) - potential ν a ε z n (M z n + 1)

/-- In every spanning chart, only countably many slopes representing
real horizontal directions give a ray with a finite zero set. -/
def SparseFiniteRays (g : Dual → ℂ) (b : C(Space,ℝ)) (v : Dual) : Prop :=
  ∀ (y : Space) (l r : Dual), v = axis y →
    (∀ i ∈ horizontal b, ∃ s t : ℂ, i = s • l + t • r) →
    Set.Countable {z : ℂ | (∃ u ∈ (directions (summand b))ᗮ, l + z • r = axis u) ∧
      {t : ℂ | g (v + t • (l + z • r)) = 0}.Finite}

theorem RadialData.not_sparse {g : Dual → ℂ} {b : C(Space,ℝ)} {v : Dual}
    (data : RadialData g b v) : ¬ SparseFiniteRays g b v := by
  rintro rare
  obtain ⟨y,l,r,μ,ν,a,M,ε,c,C,ρ,rfl,span,prob,atoms,dirs,hε,mass,hc,hC,hρ,ctrl,cut⟩ := data
  let zeros (z : ℂ) := {t : ℂ | g (axis y + t • (l + z • r)) = 0}
  have fin := finite_radial zeros ν a M hε mass hc hC hρ ctrl cut
  obtain ⟨z,hd,hz,out⟩ := (dirs.and (fin.and ((rare y l r rfl span).ae_notMem μ))).exists
  exact out ⟨hd,hz⟩

theorem sparse_of_nonpolynomial {g : Dual → ℂ} {b : C(Space,ℝ)} {k : ℕ → ℕ}
    (ht : FiniteType g) (an : AnalyticOnNhd ℂ g univ)
    (herm : ∀ z, g (bar z) = conj (g z)) (sb : ShiftBound g)
    (hk : StrictMono k) (growth : CenteredGrowth g k b)
    {q : Space} (hq : q ∈ summand b) {v : Dual}
    (bad : ¬ PolynomialAtShift (recentered g q) (horizontal b) v) :
    SparseFiniteRays (recentered g q) b v := by
  rintro y l r rfl span
  have count : Set.Countable {z : ℂ | ∃ p : Polynomial ℂ, ∀ t : ℂ,
      recentered g q (axis y + t • (l + z • r)) = p.eval t} := by
    by_contra many
    exact bad (polynomial_of_slopes (analytic_recentered an q) (axis y) l r (horizontal b) span many)
  refine count.mono ?_
  rintro z ⟨⟨u,hu,dir⟩,fin⟩
  rw [dir] at fin
  obtain ⟨p,hp⟩ := centered_polynomial ht an herm sb hk growth hq y hu fin
  exact ⟨p,fun t => by rw [dir]; exact hp t⟩

/-- Only the case of infinitely many zeros outside a countable set of
real directions requires an angular construction. -/
def AngularInput (g : Dual → ℂ) (b : C(Space,ℝ)) : Prop :=
  ∀ᶠ v in 𝓝 (0 : Dual), bar v = v → SparseFiniteRays g b v → RadialData g b v

theorem local_polynomials_of_angular {g : Dual → ℂ} {b : C(Space,ℝ)} {k : ℕ → ℕ}
    (ht : FiniteType g) (an : AnalyticOnNhd ℂ g univ)
    (herm : ∀ z, g (bar z) = conj (g z)) (sb : ShiftBound g)
    (hk : StrictMono k) (growth : CenteredGrowth g k b)
    {q : Space} (hq : q ∈ summand b) (data : AngularInput (recentered g q) b) :
    LocalPolynomials (recentered g q) (horizontal b) := by
  filter_upwards [data] with v hv real
  by_contra bad
  have rare := sparse_of_nonpolynomial ht an herm sb hk growth hq bad
  exact (hv real rare).not_sparse rare

end Matheron.Liu

namespace Matheron
open scoped Pointwise
open Liu
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "Dual₆" => (E₆ →L[ℝ] ℂ)
variable {K L : Set E₆}

/-- The two remaining implications are explicit. The first is a local
analytic assertion for each *selected* factor. The second is the
geometric implication of Theorem 39 for those same functions. -/
theorem classification_six_of_horizontal (hK : Body K) (hL : Body L)
    (localProof : covariogram K = covariogram L → ¬ Equivalent K L →
      ∀ (a b : C(E₆,ℝ)) (f g : Dual₆ → ℂ) (k : ℕ → ℕ),
      PlaneOverlap K L (summand a) (summand b) → Surface.SelectedRates hK hL a b →
      Factorization K L f g → StrictMono k → AxisGrowth f k a → AxisGrowth g k b →
      CenteredGrowth f k a → CenteredGrowth g k b →
      ∃ p ∈ summand a, ∃ q ∈ summand b, AngularInput (recentered f p) a ∧
        AngularInput (recentered g q) b)
    (geometry : covariogram K = covariogram L → ¬ Equivalent K L →
      ∀ (a b : C(E₆,ℝ)) (f g : Dual₆ → ℂ) (k : ℕ → ℕ),
      PlaneOverlap K L (summand a) (summand b) → Surface.SelectedRates hK hL a b →
      Factorization K L f g → StrictMono k → AxisGrowth f k a → AxisGrowth g k b →
      ∀ p ∈ summand a, ∀ q ∈ summand b, UniformExpansion (recentered f p) (horizontal a) →
        UniformExpansion (recentered g q) (horizontal b) → Splits (K-K)) :
    (covariogram K = covariogram L ∧ ¬ Equivalent K L) ↔ SixProducts K L := by
  refine ⟨?_,SixProducts.ambiguity⟩
  rintro ⟨eq,bad⟩
  by_contra failure
  obtain ⟨a,b,f,g,k,h,r,F,hk,x,y,hx,hy⟩ := selected_six_exception hK hL eq bad failure
  obtain ⟨p,hp,q,hq,fp,gq⟩ := localProof eq bad a b f g k h r F hk x y hx hy
  obtain ⟨sf,sg⟩ := F.shift_bounds hK hL
  have pf := local_polynomials_of_angular F.typeA F.analyticA F.hermitianA sf hk hx hp fp
  have pg := local_polynomials_of_angular F.typeB F.analyticB F.hermitianB sg hk hy hq gq
  exact failure ((sixProducts_iff_splits hK hL eq bad).mpr
    (geometry eq bad a b f g k h r F hk x y p hp q hq
      (uniform_line_expansion (analytic_recentered F.analyticA p) pf)
      (uniform_line_expansion (analytic_recentered F.analyticB q) pg)))

end Matheron
