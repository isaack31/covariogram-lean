import EdgePolynomial
import ContactGrid
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith

/-! The two-scale argument of Theorem 39. The transforms A and B here
include the factors k₁² and k₂² and the common tilt normalization. -/
open Filter Polynomial
open scoped Topology
namespace Matheron.Edge

/-- A rational function with finite image on infinitely many slopes
satisfies a polynomial identity, including away from the good slopes. -/
theorem finite_slope_quotient {F : Type*} [Field F] {S : Set F}
    (P Q : F[X]) (hs : S.Infinite) (nz : ∀ x ∈ S, Q.eval x ≠ 0)
    (small : ((fun x => P.eval x / Q.eval x) '' S).Finite) :
    ∃ c : F, P = C c * Q := by
  let f (x : F) := P.eval x / Q.eval x
  by_contra no
  apply hs
  refine Set.Finite.of_finite_fibers f small ?_
  intro c _
  by_contra hi
  have inf : (S ∩ f ⁻¹' {c}).Infinite := hi
  refine no ⟨c,eq_of_infinite_eval_eq _ _ (inf.mono ?_)⟩
  rintro x ⟨hx,h⟩
  change P.eval x / Q.eval x = c at h
  change P.eval x = (C c * Q).eval x
  rw [eval_mul,eval_C]
  exact (div_eq_iff (nz x hx)).mp h

/-- Interpolate the common slope polynomial on the repeated scale, then
clear the denominators at the target direction and the sampling nodes. -/
theorem scale_ratio {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ) (i : ι)
    (p : ℝ → ℝ[X]) (q r : ι → ℝ[X]) (A B : ℝ → ℝ)
    (inj : Set.InjOn x s) (deg : ∀ t, (p t).degree < s.card)
    (den : ∀ t, (r i).eval t ≠ 0) (nz : ∀ t, ∀ j ∈ s, (q j).eval t ≠ 0)
    (base : ∀ t, B t ≠ 0)
    (row : ∀ t, ∀ j ∈ s, (p t).eval (x j) * (q j).eval t = B t * (r j).eval t)
    (col : ∀ t, (p t).eval (x i) * (q i).eval t = A t * (r i).eval t) :
    ∃ P Q : ℝ[X], (∀ t, Q.eval t ≠ 0) ∧ ∀ t, P.eval t / Q.eval t = A t / B t := by
  let D := r i * ∏ j ∈ s, q j
  let N := q i * ∑ j ∈ s,
    C ((Lagrange.basis s x j).eval (x i)) * (r j * ∏ k ∈ s.erase j, q k)
  have ok (t : ℝ) : D.eval t ≠ 0 := by
    dsimp only [D]
    rw [eval_mul,eval_prod]
    exact mul_ne_zero (den t) (Finset.prod_ne_zero_iff.mpr (nz t))
  refine ⟨N,D,ok,fun t => (div_eq_div_iff (ok t) (base t)).mpr ?_⟩
  have interp := congrArg (eval (x i)) (Lagrange.eq_interpolate inj (deg t))
  rw [Lagrange.interpolate_apply,eval_finsetSum] at interp
  simp only [eval_mul,eval_C] at interp
  dsimp only [N,D]
  rw [eval_mul,eval_finsetSum,eval_mul (p := r i),eval_prod,
    ← mul_assoc (A t),← col t,interp,Finset.mul_sum,
    Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [eval_mul,eval_C,eval_mul,eval_prod,← Finset.mul_prod_erase s
    (fun k => (q k).eval t) hj]
  linear_combination -((q i).eval t * (Lagrange.basis s x j).eval (x i) *
    ∏ k ∈ s.erase j, (q k).eval t) * row t j hj

theorem flat_of_even_or_nonneg {P Q : ℝ[X]} (nz : ∀ t : ℝ, Q.eval t ≠ 0)
    (test : (∀ t : ℝ, P.eval (-t) / Q.eval (-t) = P.eval t / Q.eval t) ∨
      (∀ t : ℝ, 0 ≤ P.eval t / Q.eval t))
    (lim : Tendsto (fun t => P.eval t / Q.eval t) atTop (𝓝 0)) :
    Tendsto (fun t => t * (P.eval t / Q.eval t)) atTop (𝓝 0) := by
  have hQ : Q ≠ 0 := fun h => nz 0 (by rw [h,eval_zero])
  have lt := (div_tendsto_atTop_zero_iff_degree_lt hQ).mp lim
  have le : (P * X).degree ≤ Q.degree := by
    by_cases h : P = 0
    · simp [h]
    rw [degree_mul_X,degree_eq_natDegree h,degree_eq_natDegree hQ,
      ← Nat.cast_one,← Nat.cast_add,Nat.cast_le]
    exact natDegree_lt_natDegree h lt
  have eq (t : ℝ) : (P * X).eval t / Q.eval t = t * (P.eval t / Q.eval t) := by
    rw [eval_mul,eval_X]; ring
  rcases le.lt_or_eq with small|same
  · simpa only [eq] using div_tendsto_atTop_zero_of_degree_lt small
  have top := div_tendsto_atTop_leadingCoeff_div_of_degree_eq same
  have bot := (reverse_limit nz top).comp tendsto_neg_atTop_atBot
  have z : (P * X).leadingCoeff / Q.leadingCoeff = 0 := by
    rcases test with par | pos
    · have h := tendsto_nhds_unique bot (top.neg.congr' (Eventually.of_forall fun t => by
        simp only [Function.comp_apply,eq,par,neg_mul]))
      linarith only [h]
    · apply le_antisymm
      · apply le_of_tendsto bot
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        rw [Function.comp_apply,eq]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (pos (-t))
      · apply ge_of_tendsto top
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        rw [eq]
        exact mul_nonneg ht (pos t)
  simpa only [eq,z] using top

/-- Even rational decay has no term of order 1/t. -/
theorem even_flat {P Q : ℝ[X]} (nz : ∀ t : ℝ, Q.eval t ≠ 0)
    (par : ∀ t : ℝ, P.eval (-t) / Q.eval (-t) = P.eval t / Q.eval t)
    (lim : Tendsto (fun t => P.eval t / Q.eval t) atTop (𝓝 0)) :
    Tendsto (fun t => t * (P.eval t / Q.eval t)) atTop (𝓝 0) := by
  exact flat_of_even_or_nonneg nz (.inl par) lim

private theorem gap_of_even_or_ordered {P Q : ℝ[X]} {A B : ℝ → ℝ} {a : ℝ}
    (nz : ∀ t : ℝ, Q.eval t ≠ 0)
    (rat : ∀ t, P.eval t / Q.eval t = A t / B t)
    (test : (∀ t, A (-t) / B (-t) = A t / B t) ∨ (∀ t, 1 ≤ A t / B t))
    (ha : 0 < a) (la : Tendsto A atTop (𝓝 a)) (lb : Tendsto B atTop (𝓝 a)) : Tendsto (fun t => t * (A t - B t)) atTop (𝓝 0) := by
  have eq (t : ℝ) : (P-Q).eval t / Q.eval t = A t / B t - 1 := by
    rw [eval_sub,sub_div,rat,div_self (nz t)]
  have L : Tendsto (fun t => (P-Q).eval t / Q.eval t) atTop (𝓝 0) := by
    simpa only [Pi.div_apply,eq,div_self ha.ne',sub_self] using (la.div lb ha.ne').sub_const 1
  have flat : Tendsto (fun t => t * ((P-Q).eval t / Q.eval t)) atTop (𝓝 0) := by
    refine flat_of_even_or_nonneg nz ?_ L
    rcases test with par | pos
    · exact .inl fun t => by rw [eq,eq,par]
    · exact .inr fun t => by rw [eq]; exact sub_nonneg.mpr (pos t)
  have h := flat.mul lb
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [lb.eventually (lt_mem_nhds ha)] with t ht
  rw [eq,mul_assoc,sub_mul,div_mul_cancel₀ _ (show B t ≠ 0 from ne_of_gt ht),one_mul]

/-- An even rational quotient with a common nonzero limit has no
first-order difference between the two normalized transforms. -/
theorem even_gap {P Q : ℝ[X]} {A B : ℝ → ℝ} {a : ℝ}
    (nz : ∀ t : ℝ, Q.eval t ≠ 0)
    (rat : ∀ t, P.eval t / Q.eval t = A t / B t)
    (par : ∀ t, A (-t) / B (-t) = A t / B t)
    (ha : 0 < a) (la : Tendsto A atTop (𝓝 a)) (lb : Tendsto B atTop (𝓝 a)) : Tendsto (fun t => t * (A t - B t)) atTop (𝓝 0) := by
  exact gap_of_even_or_ordered nz rat (.inl par) ha la lb

/-- Ordering on the whole real axis rules out a nonzero term of order 1/t. -/
theorem ordered_gap {P Q : ℝ[X]} {A B : ℝ → ℝ} {a : ℝ}
    (nz : ∀ t : ℝ, Q.eval t ≠ 0)
    (rat : ∀ t, P.eval t / Q.eval t = A t / B t)
    (ord : ∀ t, 1 ≤ A t / B t)
    (ha : 0 < a) (la : Tendsto A atTop (𝓝 a)) (lb : Tendsto B atTop (𝓝 a)) : Tendsto (fun t => t * (A t - B t)) atTop (𝓝 0) := by
  exact gap_of_even_or_ordered nz rat (.inr ord) ha la lb

/-- The area and mixed-area excesses D and e are already averaged.
The two normalizations have a common positive limit a. -/
theorem no_two_scales {P Q : ℝ[X]} {A B D e : ℝ → ℝ} {a c u v : ℝ}
    (nz : ∀ t : ℝ, Q.eval t ≠ 0)
    (rat : ∀ t, P.eval t / Q.eval t = A t / B t)
    (par : ∀ t, A (-t) / B (-t) = A t / B t)
    (ha : 0 < a) (la : Tendsto A atTop (𝓝 a)) (lb : Tendsto B atTop (𝓝 a))
    (hv : 0 < v) (lt : v < u) (hu : u ≤ 1) (hc : 0 < c)
    (mix : ∀ᶠ t in atTop, 0 ≤ e t ∧ e t ≤ D t ∧ c ≤ t * D t ∧
      A t = a + u^2 * D t + 2*u*(1-u)*e t ∧ B t = a + v^2 * D t + 2*v*(1-v)*e t) : False := by
  have flat := even_gap nz rat par ha la lb
  let r := u + v
  let d := min r (2-r)
  have hd : 0 < d := lt_min (by unfold r; linarith) (by unfold r; linarith)
  have lo : ∀ᶠ t in atTop, (u-v)*(d*c) ≤ t*(A t-B t) := by
    filter_upwards [mix,eventually_gt_atTop (0:ℝ)] with t h ht
    obtain ⟨ep,ed,cd,ea,eb⟩ := h
    have x := mul_le_mul_of_nonneg_right (min_le_left r (2-r))
      (mul_nonneg ht.le (sub_nonneg.mpr ed))
    have y := mul_le_mul_of_nonneg_right (min_le_right r (2-r)) (mul_nonneg ht.le ep)
    calc
      _ ≤ (u-v)*(d*(t*D t)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left cd hd.le) (sub_nonneg.mpr lt.le)
      _ = (u-v)*(d*(t*(D t-e t))+d*(t*e t)) := by ring
      _ ≤ (u-v)*(r*(t*(D t-e t))+(2-r)*(t*e t)) :=
        mul_le_mul_of_nonneg_left (add_le_add x y) (sub_nonneg.mpr lt.le)
      _ = _ := by rw [ea,eb]; unfold r; ring
  exact (mul_pos (sub_pos.mpr lt) (mul_pos hd hc)).not_ge (ge_of_tendsto flat lo)

end Matheron.Edge
