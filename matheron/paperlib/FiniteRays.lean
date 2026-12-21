import SelectedSix
import RealAxis
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.Algebra.Polynomial

/-! A finite zero set on a shifted real line. Use the existing order-one
Hadamard product, and control the remaining exponential on both real rays. -/
open MeasureTheory Set Filter TauCeti
open scoped Topology RealInnerProductSpace ComplexConjugate
noncomputable section
namespace Matheron

/-- Bounded real shifts of log factors. Estimate the sum by the support
function and the difference by its real Lipschitz bound. -/
theorem ShiftPair.shift_upper {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}
    {A B : C(E,ℝ)} (pair : ShiftPair K L A B) (hK : Body K) (hL : Body L) (v : E) :
    ∃ C : ℝ, ∀ x : E, A (v+x) ≤ C + A x ∧ B (v+x) ≤ C + B x := by
  obtain ⟨R,lip⟩ := (pair.gradients hK hL).2.lipschitz hL
  obtain ⟨_,_,p,_,_⟩ := pair.shifts
  refine ⟨(hK.support 0 v + R * ‖v‖) / 2,fun x => ?_⟩
  have i (w : E) : IntegrableOn (fun y => Real.exp ⟪w,y⟫) K volume :=
    (Real.continuous_exp.comp (innerSL ℝ w).continuous).continuousOn.integrableOn_compact hK.compact
  have s : laplace K (v+x) ≤ Real.exp (hK.support 0 v) * laplace K x := by
    unfold laplace
    rw [← integral_const_mul]
    apply setIntegral_mono_on (i _) ((i x).const_mul _) hK.compact.measurableSet
    intro y hy
    rw [inner_add_left,← Real.exp_add,Real.exp_le_exp]
    have l := hK.le_support 0 v hy
    rw [sub_zero] at l
    exact add_le_add l le_rfl
  rw [p.laplace_eq hK,p.laplace_eq hK,← Real.exp_add,Real.exp_le_exp] at s
  have d := lip.dist_le_mul (v+x) x
  rw [Real.dist_eq,dist_eq_norm,add_sub_cancel_right,ContinuousMap.sub_apply,
    ContinuousMap.sub_apply,abs_le] at d
  constructor <;> linarith only [s,d.1,d.2]

namespace Liu

/-- Finite canonical products contribute a polynomial and a linear
exponential. This identity does not require conjugation symmetry. -/
theorem finite_canonical {f : ℂ → ℂ} {S : Finset ℂ}
    (off : ∀ z ∉ S, mult f z = 0) (c t : ℂ) :
    Complex.exp (c*t) * canonical (mult f) t =
      Complex.exp ((c + ∑ z ∈ S, (mult f z : ℂ) * z⁻¹)*t) *
        (∏ z ∈ S, (1 - Polynomial.C z⁻¹ * Polynomial.X) ^ mult f z).eval t := by
  rw [canonical,tprod_eq_prod (s := S) (fun z hz => by rw [off z hz,pow_zero]),
    add_mul,Finset.sum_mul,Complex.exp_add,Complex.exp_sum,Polynomial.eval_prod,
    mul_assoc,← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun z _ => ?_
  rw [Complex.weierstrassFactor_one_left,mul_pow,Polynomial.eval_pow,Polynomial.eval_sub,
    Polynomial.eval_one,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    mul_assoc (mult f z : ℂ) z⁻¹ t,Complex.exp_nat_mul,mul_comm]

theorem Ray.exp_polynomial {f : ℂ → ℂ} (h : Ray f)
    (fin : Set.Finite {z | f z = 0}) (herm : ∀ z, f (conj z) = conj (f z)) :
    ∃ (c : ℂ) (P : Polynomial ℂ), c.im = 0 ∧
      ∀ t, f t = Complex.exp (c * t) * P.eval t := by
  classical
  let S := fin.toFinset
  have off (z : ℂ) (hz : z ∉ S) : mult f z = 0 := by
    have nz : f z ≠ 0 := fun e => hz (fin.mem_toFinset.mpr e)
    rw [h.mult_eq,analyticOrderAt_eq_zero.mpr (Or.inr nz)]
    rfl
  refine ⟨deriv f 0 + ∑ z ∈ S, (mult f z : ℂ) * z⁻¹,
    ∏ z ∈ S, (1 - Polynomial.C z⁻¹ * Polynomial.X) ^ mult f z,?_,fun t => ?_⟩
  · have d : HasDerivAt (fun t : ℝ => f (t : ℂ)) (deriv f 0) 0 := by
      apply HasDerivAt.comp_ofReal
      simpa only [Complex.ofReal_zero] using (h.entire 0).hasDerivAt
    have dc : HasDerivAt (fun t : ℝ => conj (f (t : ℂ))) (conj (deriv f 0)) 0 :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 d
    have de : conj (deriv f 0) = deriv f 0 := by
      simp only [← herm,Complex.conj_ofReal] at dc
      exact dc.unique d
    have mem (z : ℂ) (hz : z ∈ S) : conj z ∈ S := by
      have ez : f z = 0 := fin.mem_toFinset.mp hz
      exact fin.mem_toFinset.mpr (show f (conj z) = 0 by rw [herm,ez,map_zero])
    have cm := h.mult_conj h (fun z => by rw [← herm,Complex.conj_conj])
    apply Complex.conj_eq_iff_im.mp
    rw [map_add,de,map_sum]
    congr 1
    refine Finset.sum_bij' (fun z _ => conj z) (fun z _ => conj z) mem mem
      (fun z _ => Complex.conj_conj z) (fun z _ => Complex.conj_conj z) ?_
    intro z _
    rw [map_mul,map_natCast,map_inv₀,← cm z]
  · rw [h.reconstruct,finite_canonical off]

/-- Every eventual exponential lower bound on the positive ray has
nonpositive exponent. No pointwise limit of growth rates is required. -/
def NoPositiveRate (g : ℝ → ℂ) : Prop :=
  ∀ c : ℝ, (∀ᶠ t : ℝ in atTop, Real.exp (c*t) ≤ ‖g t‖) → c ≤ 0

theorem Ray.polynomial_of_finite {f : ℂ → ℂ} (h : Ray f)
    (fin : Set.Finite {z | f z = 0}) (herm : ∀ z, f (conj z) = conj (f z))
    (pos : NoPositiveRate (fun t => f t)) (neg : NoPositiveRate (fun t => f (-(t : ℂ)))) :
    ∃ P : Polynomial ℂ, ∀ t, f t = P.eval t := by
  obtain ⟨c,P,ci,e⟩ := h.exp_polynomial fin herm
  have p0 : P.eval 0 = 1 := by simpa [h.at_zero] using (e 0).symm
  have lower (z : ℝ → ℂ) (hz : Tendsto (fun t => ‖z t‖) atTop atTop) :
      ∀ᶠ t : ℝ in atTop, 1 ≤ ‖P.eval (z t)‖ := by
    by_cases hp : 0 < P.degree
    · exact (P.tendsto_norm_atTop hp hz).eventually (eventually_ge_atTop 1)
    · have eq := Polynomial.eq_C_of_degree_le_zero (le_of_not_gt hp)
      rw [eq,Polynomial.eval_C] at p0
      exact Eventually.of_forall fun t => by rw [eq,Polynomial.eval_C,p0,norm_one]
  have upper : c.re ≤ 0 := by
    apply pos
    filter_upwards [lower (fun t => (t : ℂ)) (by
      simp only [Complex.norm_real]; exact tendsto_norm_atTop_atTop)] with t ht
    simp only [e,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero]
    exact le_mul_of_one_le_right (Real.exp_pos _).le ht
  have lo : -c.re ≤ 0 := by
    apply neg
    filter_upwards [lower (fun t => -(t : ℂ)) (by
      simp only [norm_neg,Complex.norm_real]; exact tendsto_norm_atTop_atTop)] with t ht
    simp only [e,norm_mul,Complex.norm_exp,mul_neg,Complex.neg_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,neg_mul]
    exact le_mul_of_one_le_right (Real.exp_pos _).le ht
  have zero : c = 0 := Complex.ext (by rw [Complex.zero_re]; linarith) (by rw [Complex.zero_im]; exact ci)
  exact ⟨P,fun t => by rw [e,zero,zero_mul,Complex.exp_zero,one_mul]⟩

theorem rate_le_of_growth {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ → ℕ} {A a : C(E,ℝ)} {u : E} {c C : ℝ}
    (hk : StrictMono k) (lim : GrowthLimit k A a)
    (lower : ∀ᶠ t : ℝ in atTop, c*t ≤ C + A (t • u)) : c ≤ a u := by
  let s := Scales.grid ∘ k
  have esc : Scales.Escapes s := Scales.grid_escapes.comp hk
  have loss : Tendsto (fun n => (s n).avg (fun t => (C + A 0) / t)) atTop (𝓝 0) :=
    esc.limit (tendsto_id.const_div_atTop _)
  have main : Tendsto (fun n => (s n).rate A u) atTop (𝓝 (a u)) := lim.conv u
  have total := main.add loss
  rw [add_zero] at total
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds (x := c)) total ?_
  obtain ⟨R,hR⟩ := eventually_atTop.1 lower
  filter_upwards [esc R] with n hn
  change c ≤ (s n).rate A u + (s n).avg (fun t => (C + A 0) / t)
  rw [Scales.rate_apply,← Scales.add]
  refine ((s n).const c).symm.trans_le ((s n).mono ?_)
  intro i hi
  have h := hR _ (hn i hi)
  change c ≤ (A ((s n).t i • u) - A 0) / (s n).t i + (C + A 0) / (s n).t i
  rw [← add_div,le_div_iff₀ ((s n).pos i)]
  linarith only [h]

theorem noPositiveRate_of_growth {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ → ℕ} {A a : C(E,ℝ)} {u : E} {g : ℝ → ℂ} {C : ℝ}
    (hk : StrictMono k) (lim : GrowthLimit k A a) (zero : a u = 0)
    (shift : ∀ᶠ t : ℝ in atTop, ‖g t‖ ≤ Real.exp C * Real.exp (A (t • u))) :
    NoPositiveRate g := by
  intro c hc
  refine (rate_le_of_growth (C := C) hk lim ?_).trans_eq zero
  filter_upwards [hc,shift] with t lo hi
  exact Real.exp_le_exp.mp ((lo.trans hi).trans_eq (Real.exp_add _ _).symm)

theorem FiniteType.line_order {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : (E →L[ℝ] ℂ) → ℂ} (ht : FiniteType g) (v u : E →L[ℝ] ℂ) :
    OrderLE (fun z : ℂ => g (v + z • u)) 1 := by
  obtain ⟨A,R,ha,hr,bound⟩ := ht
  intro a h
  refine (Asymptotics.IsBigO.of_bound (A * Real.exp (R * ‖v‖)) ?_).trans
    (isBigO_exp_mul_norm_rpow (R * ‖u‖) h)
  refine Eventually.of_forall fun z => ?_
  rw [Real.norm_eq_abs,Real.abs_exp,Real.rpow_one,
    mul_assoc,← Real.exp_add]
  refine (bound _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ha)
  calc
    _ ≤ R * (‖v‖ + ‖z • u‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hr
    _ = _ := by rw [norm_smul]; ring

theorem FiniteType.shifted_ray {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : (E →L[ℝ] ℂ) → ℂ} (ht : FiniteType g) (an : AnalyticOnNhd ℂ g univ)
    (v u : E →L[ℝ] ℂ) (nv : g v ≠ 0) : Ray (fun z : ℂ => g (v + z • u) / g v) := by
  refine ⟨?_,?_,?_⟩
  · intro z
    have path : AnalyticAt ℂ (fun w : ℂ => v + w • u) z :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have d := (an (v + z • u) (mem_univ _)).differentiableAt.comp z path.differentiableAt
    simpa only [Function.comp_def,div_eq_mul_inv] using d.mul_const (g v)⁻¹
  · have zero : (0 : ℂ) • u = 0 := by
      ext1 x
      exact zero_mul (u x)
    rw [zero,add_zero,div_self nv]
  · simp only [div_eq_mul_inv]
    exact (ht.line_order v u).mul (orderLE_const _ _)

variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "W" => (V →L[ℝ] ℂ)

/-- A finite zero set forces polynomiality at a fixed real shift.
The bound on log increments is only for this one shift. -/
theorem shifted_polynomial {g : W → ℂ} {A a : C(V,ℝ)} {k : ℕ → ℕ}
    (ht : FiniteType g) (an : AnalyticOnNhd ℂ g univ)
    (herm : ∀ z, g (bar z) = conj (g z)) (ax : ∀ x, g (axis x) = ↑(Real.exp (A x)))
    (hk : StrictMono k) (lim : GrowthLimit k A a) (v u : V) {C : ℝ}
    (shift : ∀ x, A (v+x) ≤ C + A x) (pu : a u = 0) (nu : a (-u) = 0)
    (fin : Set.Finite {z : ℂ | g (axis v + z • axis u) = 0}) :
    ∃ P : Polynomial ℂ, ∀ z : ℂ, g (axis v + z • axis u) = P.eval z := by
  have nv : g (axis v) ≠ 0 := by rw [ax]; exact_mod_cast (Real.exp_pos _).ne'
  have low (w : V) (zw : a w = 0) :
      NoPositiveRate (fun t => g (axis v + (t : ℂ) • axis w) / g (axis v)) := by
    apply noPositiveRate_of_growth (C := C - A v) hk lim zw
    refine Eventually.of_forall fun t => ?_
    rw [axis_scale,← map_add,ax,ax,norm_div,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (Real.exp_pos _).le,
      ← Real.exp_sub,← Real.exp_add,Real.exp_le_exp]
    linarith only [shift (t • w)]
  have hs : ∀ z : ℂ, g (axis v + conj z • axis u) / g (axis v) =
      conj (g (axis v + z • axis u) / g (axis v)) := by
    intro z
    have path : bar (axis v + z • axis u) = axis v + conj z • axis u := by
      apply ContinuousLinearMap.ext
      intro x
      change conj ((⟪v,x⟫ : ℂ) + z * (⟪u,x⟫ : ℂ)) = (⟪v,x⟫ : ℂ) + conj z * (⟪u,x⟫ : ℂ)
      simp
    rw [map_div₀,← herm,path,ax,Complex.conj_ofReal]
  have fin' : Set.Finite {z : ℂ | g (axis v + z • axis u) / g (axis v) = 0} := by
    simpa only [div_eq_zero_iff,nv,or_false] using fin
  have rev (t : ℝ) : -(t : ℂ) • axis u = (t : ℂ) • axis (-u) := by
    rw [map_neg]
    ext1 x
    change -(t : ℂ) * axis u x = (t : ℂ) * -(axis u x)
    rw [neg_mul,mul_neg]
  obtain ⟨p,hp⟩ := (ht.shifted_ray an (axis v) (axis u) nv).polynomial_of_finite
    fin' hs (low u pu) (by simp_rw [rev]; exact low (-u) nu)
  refine ⟨Polynomial.C (g (axis v)) * p,fun t => ?_⟩
  rw [Polynomial.eval_C_mul,← hp,mul_comm,div_mul_cancel₀ _ nv]

def ShiftBound (g : W → ℂ) : Prop :=
  ∃ A : C(V,ℝ), (∀ x, g (axis x) = ↑(Real.exp (A x))) ∧
    ∀ v, ∃ C : ℝ, ∀ x, A (v+x) ≤ C + A x

theorem Factorization.shift_bounds {K L : Set V} {f g : W → ℂ}
    (h : Factorization K L f g) (hK : Body K) (hL : Body L) :
    ShiftBound f ∧ ShiftBound g := by
  obtain ⟨F,ax,bx⟩ := Surface.physical_fields_for_factors hK hL h
  have pair := F.pair.shifts hK hL
  refine ⟨⟨F.A,ax,?_⟩,⟨F.B,bx,?_⟩⟩
  · intro v
    obtain ⟨C,hC⟩ := pair.shift_upper hK hL v
    exact ⟨C,fun x => (hC x).1⟩
  · intro v
    obtain ⟨C,hC⟩ := pair.shift_upper hK hL v
    exact ⟨C,fun x => (hC x).2⟩

theorem FiniteType.recenter {g : W → ℂ} (ht : FiniteType g) (q : V) :
    FiniteType (recentered g q) := by
  obtain ⟨A,R,ha,hr,b⟩ := ht
  refine ⟨A,R + ‖q‖,ha,add_nonneg hr (norm_nonneg _),fun z => ?_⟩
  rw [recentered,norm_mul,Complex.norm_exp]
  refine (mul_le_mul_of_nonneg_right (b z) (Real.exp_pos _).le).trans ?_
  rw [mul_assoc,← Real.exp_add,add_mul,mul_comm ‖q‖]
  apply mul_le_mul_of_nonneg_left _ ha
  apply Real.exp_le_exp.mpr
  have h : (-(z q)).re ≤ ‖z‖ * ‖q‖ :=
    (Complex.re_le_norm _).trans (by rw [norm_neg]; exact z.le_opNorm q)
  exact add_le_add le_rfl h

/-- The selected common subsequence already rules out the exponential
factor for every real horizontal direction and every fixed real shift. -/
theorem centered_polynomial {g : W → ℂ} {a : C(V,ℝ)} {k : ℕ → ℕ}
    (ht : FiniteType g) (an : AnalyticOnNhd ℂ g univ)
    (herm : ∀ z, g (bar z) = conj (g z)) (sb : ShiftBound g)
    (hk : StrictMono k) (growth : CenteredGrowth g k a)
    {q : V} (hq : q ∈ summand a) (v : V) {u : V}
    (hu : u ∈ (directions (summand a))ᗮ)
    (fin : Set.Finite {z : ℂ | recentered g q (axis v + z • axis u) = 0}) :
    ∃ P : Polynomial ℂ, ∀ z : ℂ, recentered g q (axis v + z • axis u) = P.eval z := by
  obtain ⟨A,ax,sh⟩ := sb
  obtain ⟨C,inc⟩ := sh v
  obtain ⟨⟨B,bx,lim⟩,zero⟩ := growth q hq
  have id (y : V) : B y = A y - ⟪y,q⟫ := by
    apply Real.exp_injective
    apply Complex.ofReal_injective
    rw [← bx,recentered,ax,Complex.ofReal_exp,Complex.ofReal_exp,← Complex.exp_add,
      Complex.ofReal_sub,sub_eq_add_neg]
    rfl
  refine shifted_polynomial (C := C - ⟪v,q⟫) (ht.recenter q) (analytic_recentered an q)
    ?_ bx hk lim v u ?_ (zero _ hu) (zero _ (Submodule.neg_mem _ hu)) fin
  · intro z
    rw [recentered,recentered,herm,bar_apply,map_mul,← Complex.exp_conj,map_neg]
  · intro x
    rw [id,id,inner_add_left]
    linarith only [inc x]

end Liu
end Matheron
