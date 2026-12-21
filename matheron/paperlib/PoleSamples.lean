import RationalSamples

/-! A meromorphic translate with infinitely many genuine poles cannot
be a second rational observation of the slope that parametrizes the
squared dilation ratio. -/
open Set Polynomial
noncomputable section
namespace Matheron.DoubleTilt

variable {H : ℂ → ℂ} {κ : Type} {x y A B : κ → ℝ} {d : ℝ}

/-- Select a real tilt without common zeros in the two translates. -/
theorem disjoint_shift (an : Differentiable ℂ H) (nz : ∃ w, H w ≠ 0) (hd : d ≠ 0) :
    ∃ t : ℝ, t ≠ 0 ∧ ∀ z, H z = 0 → H (z + ↑(t*d)) ≠ 0 := by
  have sm := Boundary.grid_countable an nz
  let S := {z | H z = 0}
  let T := insert 0 ((fun p : ℂ × ℂ => (p.2-p.1).re / d) '' (S ×ˢ S))
  have bad : T.Countable := ((sm.prod sm).image _).insert 0
  obtain ⟨t,ht⟩ : ∃ t, t ∉ T := by
    by_contra! h
    exact Set.not_countable_univ (α := ℝ) (bad.mono fun t _ => h t)
  refine ⟨t,fun z => ht (Or.inl z),fun z hz e => ht (Or.inr ?_)⟩
  refine ⟨(z,z+↑(t*d)),⟨hz,e⟩,?_⟩
  simp only [add_sub_cancel_left,Complex.ofReal_re,mul_div_cancel_right₀ _ hd]

private theorem highest_row {n : ℕ} (c : Fin (n+1) × Fin (n+1) → ℝ) (m : Fin (n+1))
    (nz : ∃ i, c (i,m) ≠ 0) :
    (∑ i : Fin (n+1), C (c (i,m) : ℂ) * X^(2*i.val) : ℂ[X]) ≠ 0 := by
  obtain ⟨k,hk⟩ := nz
  intro eq
  have h := congrArg (fun p : ℂ[X] => p.coeff (2*k.val)) eq
  simp only [finsetSum_coeff,coeff_C_mul,coeff_X_pow,coeff_zero] at h
  rw [Finset.sum_eq_single k] at h
  · exact hk (by simpa using h)
  · intro j _ ne
    have out : 2*j.val ≠ 2*k.val := by omega
    simp [Ne.symm out]
  · simp

theorem pole_obstruction (an : Differentiable ℂ H)
    (roots : {z | H z = 0}.Infinite) (hd : d ≠ 0)
    (sep : ∀ z, H z = 0 → H (z + d) ≠ 0)
    (many : ¬ (range x).Countable) (pos : ∀ j, x j ≠ 0)
    (ha : RationalSamples y A) (hb : RationalSamples y B)
    (ra : ∀ j, (A j : ℂ) = ((x j : ℂ)+d)^2/(x j : ℂ)^2)
    (rb : ∀ j, (B j : ℂ) = H ((x j : ℂ)+d) / H (x j)) (ne : ∀ j, H (x j) ≠ 0) :
    False := by
  obtain ⟨n,c,m,nz,top,eq⟩ := ha.relation hb
  let R (z : ℂ) := ∑ k, (c k : ℂ) *
    (((z+d)^2)^k.1.val * (z^2)^(n-k.1.val)) *
    (H (z+d)^k.2.val * H z^(m.val-k.2.val))
  have entire : Differentiable ℂ R := by
    unfold R
    fun_prop
  have ident (z : ℂ) : R z = 0 := by
    refine extend_zeros many entire (fun j => ?_) z
    have e := congrArg Complex.ofReal (eq j)
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_zero,ra,rb] at e
    have hx : (x j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pos j)
    unfold R
    refine Eq.trans ?_ (show (∑ k, (c k : ℂ) *
      (((x j : ℂ)+d)^2 / (x j : ℂ)^2)^k.1.val *
      (H ((x j : ℂ)+d) / H (x j))^k.2.val) *
      (((x j : ℂ)^2)^n * H (x j)^m.val) = 0 by rw [e,zero_mul])
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : c k = 0
    · simp [h]
    rw [clear_power (pow_ne_zero 2 hx) (Nat.le_of_lt_succ k.1.isLt),
      clear_power (ne j) (show k.2.val ≤ m.val from top k h)]
    ring
  let P : ℂ[X] := ∑ i : Fin (n+1), C (c (i,m) : ℂ) * X^(2*i.val)
  let r (z : ℂ) := (z+d)/z
  let S := {z | H z = 0} \ {0}
  have inf : S.Infinite := roots.sdiff (finite_singleton _)
  have inj : InjOn r S := by
    intro z hz w hw e
    have h := (div_eq_div_iff (show z ≠ 0 from hz.2) (show w ≠ 0 from hw.2)).mp e
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hd)
    linear_combination -h
  apply (inf.image inj) ((finite_setOfPred_isRoot (highest_row c m nz)).subset ?_)
  rintro _ ⟨z,⟨hz,hz0⟩,rfl⟩
  change P.eval (r z) = 0
  have u : z ≠ 0 := hz0
  have v := sep z hz
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero n (pow_ne_zero 2 u)) (pow_ne_zero m.val v))
  rw [zero_mul,← ident z]
  simp only [R,Fintype.sum_prod_type,P,eval_finsetSum,eval_mul,eval_C,eval_X,eval_pow,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single m]
  · rw [clear_power (pow_ne_zero 2 u) (Nat.le_of_lt_succ i.isLt),
      Nat.sub_self,pow_zero,pow_mul]
    unfold r
    rw [div_pow]
    ring
  · intro l _ out
    by_cases zc : c (i,l) = 0
    · simp [zc]
    have lt : l < m := lt_of_le_of_ne (top (i,l) zc) out
    have h : m.val - l.val ≠ 0 := by omega
    change H z = 0 at hz
    simp only [hz,zero_pow h,mul_zero]
  · simp

end Matheron.DoubleTilt
