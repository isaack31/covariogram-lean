import HadamardSplit
import Mathlib.LinearAlgebra.Lagrange

/-! Hadamard products for entire quotients of two functions of order
at most one. No growth assumption on the quotient itself is needed.
The representation as a quotient survives polynomial interpolation. -/
open Set Filter Polynomial TauCeti
open scoped Topology
noncomputable section
namespace Matheron.Liu

def OrderQuotient (h : ℂ → ℂ) : Prop :=
  ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 0 ≠ 0 ∧ OrderLE g 1 ∧ OrderLE (fun z => h z * g z) 1

variable {h f : ℂ → ℂ}

theorem OrderQuotient.add (hf : OrderQuotient f) (hh : OrderQuotient h) :
    OrderQuotient (fun z => f z + h z) := by
  obtain ⟨a,da,na,ga,fa⟩ := hf
  obtain ⟨b,db,nb,gb,hb⟩ := hh
  refine ⟨fun z => a z * b z,da.mul db,mul_ne_zero na nb,ga.mul gb,?_⟩
  convert (fa.mul gb).add (hb.mul ga) using 1
  ext1 z
  ring

theorem OrderQuotient.mul_const (hh : OrderQuotient h) (c : ℂ) :
    OrderQuotient (fun z => h z * c) := by
  obtain ⟨a,da,na,ga,ha⟩ := hh
  refine ⟨a,da,na,ga,?_⟩
  convert ha.const_mul c using 1
  ext1 z
  ring

theorem OrderQuotient.sum {S : Finset ℂ} {q : ℂ → ℂ → ℂ}
    (terms : ∀ s ∈ S, OrderQuotient (q s)) : OrderQuotient (fun z => ∑ s ∈ S, q s z) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => 1,differentiable_const _,one_ne_zero,orderLE_const _ _,orderLE_const _ _⟩
  | @insert s S hs ih =>
    simp only [Finset.sum_insert hs]
    exact (terms s (Finset.mem_insert_self _ _)).add
      (ih fun t ht => terms t (Finset.mem_insert_of_mem ht))

theorem coeff_samples {D : Finset ℂ} {d : ℕ} (card : D.card = d+1) (k : ℕ)
    {p : ℂ[X]} (deg : p.natDegree ≤ d) :
    p.coeff k = ∑ s ∈ D, p.eval s * (Lagrange.basis D id s).coeff k := by
  have inj : InjOn (id : ℂ → ℂ) (D : Set ℂ) := Function.injective_id.injOn
  have small : p.degree < ↑D.card := by
    apply degree_le_natDegree.trans_lt
    rw [card]
    exact_mod_cast Nat.lt_succ_of_le deg
  simpa only [Lagrange.interpolate_apply,finsetSum_coeff,coeff_C_mul,id] using
    congrArg (fun q : ℂ[X] => q.coeff k) (Lagrange.eq_interpolate inj small)

theorem OrderQuotient.coeff {P : ℂ → ℂ[X]} {d : ℕ} {S : Set ℂ}
    (deg : ∀ z, (P z).natDegree ≤ d) (inf : S.Infinite)
    (rows : ∀ s ∈ S, OrderQuotient (fun z => (P z).eval s)) (k : ℕ) :
    OrderQuotient (fun z => (P z).coeff k) := by
  classical
  obtain ⟨B,sub,card⟩ := inf.exists_subset_card_eq (d+1)
  simp_rw [fun z => coeff_samples card k (deg z)]
  exact OrderQuotient.sum (q := fun s z => (P z).eval s * (Lagrange.basis B id s).coeff k)
    fun s hs => (rows s (sub hs)).mul_const _

theorem entire_mult (dh : Differentiable ℂ h) (a : ℂ) :
    mult h a = (analyticOrderAt h a).toNat := by
  have ah := Complex.analyticOnNhd_univ_iff_differentiable.mpr dh
  rw [mult,ah.meromorphicOn.divisor_eq_analyticOrderNatAt (dh.analyticAt a) (mem_univ _),
    Int.toNat_natCast]
  rfl

theorem mult_off (dh : Differentiable ℂ h) {a : ℂ} (nz : h a ≠ 0) : mult h a = 0 := by
  rw [entire_mult dh,analyticOrderAt_eq_zero.mpr (.inr nz)]
  rfl

/-- Cancel the divisor of the denominator first. The analytic identity
only requires pointwise division near the origin. -/
theorem OrderQuotient.hadamard (hh : OrderQuotient h)
    (dh : Differentiable ℂ h) (nh : h 0 ≠ 0) :
    SquareSum (mult h) ∧ ∃ c : ℂ, ∀ z, h z = h 0 * (Complex.exp (c*z) * canonical (mult h) z) := by
  obtain ⟨g,dg,ng,og,oh⟩ := hh
  let F (z : ℂ) := (h z * g z) / (h 0 * g 0)
  let G (z : ℂ) := g z / g 0
  have rf : Ray F := ⟨(dh.mul dg).div_const _,div_self (mul_ne_zero nh ng),by
    simp only [F,div_eq_mul_inv]
    exact oh.mul (orderLE_const _ _)⟩
  have rg : Ray G := ⟨dg.div_const _,div_self ng,by
    simp only [G,div_eq_mul_inv]
    exact og.mul (orderLE_const _ _)⟩
  have e : F = (fun _ => (h 0)⁻¹) * (h * G) := by
    funext z
    simp only [F,G,Pi.mul_apply]
    ring
  have split : mult F = mult h + mult G := by
    funext a
    have ord : analyticOrderAt F a = analyticOrderAt h a + analyticOrderAt G a := by
      rw [e,analyticOrderAt_const_mul ((dh.mul rg.entire).analyticAt a),
        ite_eq_right (inv_ne_zero nh),analyticOrderAt_mul (dh.analyticAt a) (rg.entire.analyticAt a)]
    have fin : analyticOrderAt h a ≠ ⊤ := fun he => rf.finite a (by simp [ord,he])
    rw [Pi.add_apply,rf.mult_eq,rg.mult_eq,entire_mult dh,ord,ENat.toNat_add fin (rg.finite a)]
  have sm : SquareSum (mult h) := rf.sums.mono fun a => by
    rw [split,Pi.add_apply]
    exact Nat.le_add_right _ _
  let c := deriv F 0 - deriv G 0
  let H (z : ℂ) := h 0 * (Complex.exp (c*z) * canonical (mult h) z)
  have germ : h =ᶠ[𝓝 0] H := by
    filter_upwards [rg.entire.continuous.continuousAt.eventually_ne
      (ne_of_eq_of_ne rg.at_zero one_ne_zero)] with z hz
    apply mul_right_cancel₀ hz
    have rel := congrFun e z
    have fac : h z * G z = h 0 * F z := by
      rw [rel,Pi.mul_apply,mul_inv_cancel_left₀ nh]
      rfl
    rw [fac,rf.reconstruct,split,canonical_add sm rg.sums,rg.reconstruct]
    have ec : Complex.exp (deriv F 0 * z) =
        Complex.exp (c*z) * Complex.exp (deriv G 0 * z) := by
      rw [← Complex.exp_add]
      simp only [c,sub_mul,sub_add_cancel]
    rw [ec]
    unfold H
    ring
  have dH : Differentiable ℂ H :=
    (((differentiable_const _).mul differentiable_id).cexp.mul sm.entire).const_mul _
  exact ⟨sm,c,fun z => (Complex.analyticOnNhd_univ_iff_differentiable.mpr dh).eqOn_of_preconnected_of_eventuallyEq
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr dH) isPreconnected_univ (mem_univ _) germ (mem_univ z)⟩

theorem OrderQuotient.exponential (hh : OrderQuotient h)
    (dh : Differentiable ℂ h) (nh : ∀ z, h z ≠ 0) :
    ∃ c : ℂ, ∀ z, h z = h 0 * Complex.exp (c*z) := by
  obtain ⟨_,c,hc⟩ := hh.hadamard dh (nh 0)
  exact ⟨c,fun z => by simpa [canonical,fun a => mult_off dh (nh a)] using hc z⟩

end Matheron.Liu
