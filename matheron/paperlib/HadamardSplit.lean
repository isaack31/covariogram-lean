import Assembly
import TauCeti.Analysis.Meromorphic.Conj
import TauCeti.Analysis.Complex.Hadamard.OrderOne

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate
noncomputable section
namespace Matheron.Liu

/-! The two canonical products on a complex line. The multiplicities
are whole-plane analytic orders. These products need not glue when
zeros of different components collide on a special line. -/

/-- The normalized functions arising on a line through the origin. -/
structure Ray (f : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ f
  at_zero : f 0 = 1
  order : OrderLE f 1

variable {f g : ℂ → ℂ}

def mult (f : ℂ → ℂ) (z : ℂ) := (MeromorphicOn.divisor f univ z).toNat
def common (f g : ℂ → ℂ) (z : ℂ) := min (mult f z) (mult g z)
def rest (f g : ℂ → ℂ) (z : ℂ) := mult f z - mult g z

theorem Ray.mult_eq (h : Ray f) (z : ℂ) : mult f z = (analyticOrderAt f z).toNat := by
  have ha := Complex.analyticOnNhd_univ_iff_differentiable.mpr h.entire
  rw [mult, ha.meromorphicOn.divisor_eq_analyticOrderNatAt (h.entire.analyticAt z) (mem_univ _),
    Int.toNat_natCast]
  rfl

theorem Ray.finite (h : Ray f) (z : ℂ) : analyticOrderAt f z ≠ ⊤ := by
  have ha := Complex.analyticOnNhd_univ_iff_differentiable.mpr h.entire
  apply ha.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ 0) (mem_univ z)
  rw [analyticOrderAt_eq_zero.mpr (Or.inr (by rw [h.at_zero]; norm_num))]
  simp

private theorem reflected_order (f : ℂ → ℂ) (z : ℂ) :
    analyticOrderAt (fun x => f (-x)) z = analyticOrderAt f (-z) := by
  have h : deriv (fun x : ℂ => -x) z ≠ 0 := by
    have d : HasDerivAt (fun x : ℂ => -x) (-1) z := (hasDerivAt_id' z).neg
    rw [d.deriv]
    norm_num
  exact analyticOrderAt_comp_of_deriv_ne_zero (by fun_prop) h

theorem Ray.balance (hf : Ray f) (hg : Ray g)
    (eq : ∀ t, f t * f (-t) = g t * g (-t)) (z : ℂ) :
    mult f z + mult f (-z) = mult g z + mult g (-z) := by
  have same : f * (fun t => f (-t)) = g * (fun t => g (-t)) := funext eq
  have tr := congrArg (fun p : ℂ → ℂ => analyticOrderAt p z) same
  have flip {p : ℂ → ℂ} (h : Ray p) : AnalyticAt ℂ (fun t => p (-t)) z :=
    (h.entire.comp (differentiable_id.neg)).analyticAt z
  change analyticOrderAt (f * _) z = analyticOrderAt (g * _) z at tr
  rw [analyticOrderAt_mul (hf.entire.analyticAt _) (flip hf),
    analyticOrderAt_mul (hg.entire.analyticAt _) (flip hg), reflected_order, reflected_order] at tr
  rw [hf.mult_eq, hf.mult_eq, hg.mult_eq, hg.mult_eq,
    ← ENat.toNat_add (hf.finite z) (hf.finite (-z)),
    ← ENat.toNat_add (hg.finite z) (hg.finite (-z)), tr]

theorem Ray.split (hf : Ray f) (hg : Ray g)
    (eq : ∀ t, f t * f (-t) = g t * g (-t)) (z : ℂ) :
    mult f z = common f g z + rest f g z ∧
    mult g z = common f g z + rest f g (-z) := by
  have e := hf.balance hg eq z
  unfold common rest
  omega

/-- Genus-one product with integer multiplicities. -/
def canonical (m : ℂ → ℕ) (s : ℂ) :=
  ∏' z : ℂ, Complex.weierstrassFactor 1 (z⁻¹ * s) ^ m z

def SquareSum (m : ℂ → ℕ) := Summable (fun z : ℂ => (m z : ℝ) * ‖z⁻¹‖ ^ 2)
variable {m n : ℂ → ℕ}

theorem Ray.sums (hf : Ray f) : SquareSum (mult f) := by
  let S := (MeromorphicOn.divisor f univ).support
  have sub : Function.support (fun z : ℂ => (mult f z : ℝ) * ‖z⁻¹‖ ^ 2) ⊆ S := by
    intro z hz
    by_contra hn
    have e : MeromorphicOn.divisor f univ z = 0 := by simpa [S] using hn
    exact hz (by simp [mult, e])
  have hs := hf.order.summable_divisor_toNat_mul_norm_inv_sq hf.entire (by norm_num)
  exact ((hasSum_subtype_iff_of_support_subset sub).mp hs.hasSum).summable

theorem SquareSum.mono (h : SquareSum n) (le : ∀ z, m z ≤ n z) : SquareSum m :=
  Summable.of_nonneg_of_le (fun _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    (fun z => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le z)) (sq_nonneg _)) h

theorem SquareSum.entire (h : SquareSum m) : Differentiable ℂ (canonical m) :=
  Complex.differentiable_tprod_weierstrassFactor_one_pow (fun z : ℂ => z⁻¹) m h

theorem SquareSum.prod (h : SquareSum m) (s : ℂ) :
    HasProd (fun z : ℂ => Complex.weierstrassFactor 1 (z⁻¹ * s) ^ m z) (canonical m s) :=
  (Complex.hasProdLocallyUniformlyOn_weierstrassFactor_one_pow
    (fun z : ℂ => z⁻¹) m h).hasProd (mem_univ s)

theorem canonical_zero (m : ℂ → ℕ) : canonical m 0 = 1 := by
  simp [canonical, Complex.weierstrassFactor_zero]

theorem canonical_reverse (m : ℂ → ℕ) (s : ℂ) :
    canonical (fun z => m (-z)) s = canonical m (-s) := by
  unfold canonical
  rw [← (Equiv.neg ℂ).tprod_eq (fun z : ℂ => Complex.weierstrassFactor 1 (z⁻¹ * -s) ^ m z)]
  simp [Equiv.neg_apply]

theorem canonical_add (hm : SquareSum m) (hn : SquareSum n) (s : ℂ) :
    canonical (m + n) s = canonical m s * canonical n s := by
  simp only [canonical, Pi.add_apply, pow_add]
  exact (hm.prod s).multipliable.tprod_mul (hn.prod s).multipliable

theorem Ray.reconstruct (h : Ray f) (s : ℂ) :
    f s = Complex.exp (deriv f 0 * s) * canonical (mult f) s := by
  have r := h.order.eq_mul_cexp_logDeriv_mul_divisorProductOne h.entire
    (by rw [h.at_zero]; norm_num) s
  rw [logDeriv_apply, h.at_zero, div_one, one_mul, divisorProductOne_eq_tprod] at r
  exact r


theorem Ray.common_sum (h : Ray f) (g : ℂ → ℂ) : SquareSum (common f g) :=
  h.sums.mono (fun _ => min_le_left _ _)

theorem Ray.rest_sum (h : Ray f) (g : ℂ → ℂ) : SquareSum (rest f g) :=
  h.sums.mono (fun _ => Nat.sub_le _ _)

/-- Both transforms have the same first product. Their second products
are related by reflection, with no division at the common zeros. -/
theorem Ray.products (hf : Ray f) (hg : Ray g)
    (eq : ∀ t, f t * f (-t) = g t * g (-t)) (s : ℂ) :
    f s = Complex.exp (deriv f 0 * s) * (canonical (common f g) s * canonical (rest f g) s) ∧
    g s = Complex.exp (deriv g 0 * s) * (canonical (common f g) s * canonical (rest f g) (-s)) := by
  let n' : ℂ → ℕ := fun z => rest f g (-z)
  have f_eq : mult f = common f g + rest f g := funext fun z => (hf.split hg eq z).1
  have g_eq : mult g = common f g + n' := funext fun z => (hf.split hg eq z).2
  have ns : SquareSum n' := hg.sums.mono fun z => by
    rw [g_eq, Pi.add_apply]
    exact Nat.le_add_left _ _
  constructor
  · rw [hf.reconstruct s, f_eq, canonical_add (hf.common_sum g) (hf.rest_sum g)]
  · rw [hg.reconstruct s, g_eq, canonical_add (hf.common_sum g) ns, ← canonical_reverse]

/-- Reflection of the source permutes the zeros, with multiplicity. -/
theorem Ray.mult_neg (h : Ray f) (k : Ray g) (e : ∀ z, g z = f (-z)) (z : ℂ) :
    mult g z = mult f (-z) := by
  rw [h.mult_eq, k.mult_eq, show g = fun x => f (-x) from funext e, reflected_order]

theorem Ray.mult_conj (h : Ray f) (k : Ray g) (e : ∀ z, g z = conj (f (conj z)))
    (z : ℂ) : mult g z = mult f (conj z) := by
  have a := (Complex.analyticOnNhd_univ_iff_differentiable.mpr h.entire).meromorphicOn
  have b := (Complex.analyticOnNhd_univ_iff_differentiable.mpr k.entire).meromorphicOn
  rw [mult, mult, a.divisor_apply (mem_univ _), b.divisor_apply (mem_univ _),
    show g = conj ∘ f ∘ conj from funext e, TauCeti.meromorphicOrderAt_conj_conj]

theorem canonical_conj (h : SquareSum m) (s : ℂ) :
    canonical (fun z => m (conj z)) s = conj (canonical m (conj s)) := by
  let e : Equiv.Perm ℂ := Complex.conjCLE.toEquiv
  have ec (z) : e z = conj z := rfl
  unfold canonical
  rw [(h.prod (conj s)).multipliable.map_tprod (starRingEnd ℂ) Complex.continuous_conj,
    ← e.tprod_eq (fun z : ℂ => conj (Complex.weierstrassFactor 1 (z⁻¹ * conj s) ^ m z))]
  simp [ec, Complex.weierstrassFactor_one_left, ← Complex.exp_conj]

end Matheron.Liu
