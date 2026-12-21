import ChordQuotient
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-! A finite relation between translates at multiples of π forces
finite support of the chord measure. The endpoint mass is allowed to
be infinite. Only differences of cosines are integrated. -/
open Set Real MeasureTheory Matheron.Corner
noncomputable section
namespace Matheron.DoubleTilt

variable {n : ℕ} {c : Fin n → ℝ} {ρ : Measure ℝ}

open Polynomial Polynomial.Chebyshev in
private theorem finite_cosine_zeros (nz : ∃ i, c i ≠ 0) :
    {a ∈ Icc (0:ℝ) 1 | (∑ i, c i * cos (i.val*π*a)) = 0}.Finite := by
  classical
  let p := ∑ i : Fin n, C (c i) * T ℝ (i.val:ℤ)
  obtain ⟨k,hk⟩ := nz
  let s := Finset.univ.filter fun i => c i ≠ 0
  have ne : s.Nonempty := ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  let j := s.max' ne
  have cj : c j ≠ 0 := (Finset.mem_filter.mp (s.max'_mem ne)).2
  have nonzero : p ≠ 0 := by
    intro eq
    have e := congrArg (fun q : ℝ[X] => q.coeff j.val) eq
    simp only [p,finsetSum_coeff,coeff_C_mul,coeff_zero] at e
    rw [Finset.sum_eq_single j] at e
    · have h := leadingCoeff_ne_zero.mpr (T_ne_zero ℝ (j.val:ℤ))
      rw [← coeff_natDegree,natDegree_T,Int.natAbs_natCast] at h
      exact mul_ne_zero cj h e
    · intro i _ ne
      by_cases z : c i = 0
      · rw [z,zero_mul]
      have lt : i < j := lt_of_le_of_ne (s.le_max' i
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩)) ne
      rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_T,Int.natAbs_natCast];exact lt),
        mul_zero]
    · simp
  have bound {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : π*x ∈ Icc (0:ℝ) π :=
    ⟨mul_nonneg pi_pos.le hx.1,mul_le_of_le_one_right pi_pos.le hx.2⟩
  apply Set.Finite.of_finite_image (f := fun a => cos (π*a))
  · apply (finite_setOfPred_isRoot nonzero).subset
    rintro _ ⟨a,⟨_,ha⟩,rfl⟩
    change p.eval (cos (π*a)) = 0
    simpa only [p,eval_finsetSum,eval_mul,eval_C,T_real_cos,
      Int.cast_natCast,← mul_assoc] using ha
  · intro x hx y hy eq
    exact mul_left_cancel₀ pi_pos.ne' (strictAntiOn_cos.injOn (bound hx.1) (bound hy.1) eq)

private def diffCos (t a : ℝ) := cos (t*a) - cos t

/-- Symmetrization cancels the sine terms before integration. -/
theorem finite_knots (hi : Integrable (fun a : ℝ => 1-a) ρ)
    (supp : ∀ᵐ a ∂ρ, a ∈ Icc (0:ℝ) 1) (nz : ∃ i, c i ≠ 0)
    (endpt : ∑ i, c i * cos (i.val*π) = 0)
    (rel : ∀ t : ℝ, sin t = 0 →
      ∑ i, c i * (∫ a, cos ((t+i.val*π)*a) - cos (t+i.val*π) ∂ρ) = 0) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ᵐ a ∂ρ, a ∈ S := by
  let f (a : ℝ) := ∑ i, c i * cos (i.val*π*a)
  have gram (k : Fin n) : Integrable (fun a => 2 * cos (k.val*π*a) * f a) ρ ∧
      (∫ a, 2 * cos (k.val*π*a) * f a ∂ρ) = 0 := by
    let t := k.val*π
    let g (s : ℝ) (a : ℝ) := ∑ i, c i * diffCos (s+i.val*π) a
    have int (s : ℝ) (i : Fin n) :
        Integrable (fun a => c i * diffCos (s+i.val*π) a) ρ :=
      (chord_diff_integrable hi _).const_mul _
    have ig (s : ℝ) : Integrable (g s) ρ := integrable_finsetSum _ fun i _ => int s i
    have zero (s : ℝ) (hs : sin s = 0) : (∫ a, g s a ∂ρ) = 0 := by
      unfold g
      rw [integral_finsetSum _ (fun i _ => int s i)]
      simp only [integral_const_mul,diffCos]
      exact rel s hs
    have pair : (fun a => 2 * cos (k.val*π*a) * f a) = fun a => g t a + g (-t) a := by
      funext a
      change 2 * cos (t*a) * f a = _
      rw [← sub_zero (2 * _ * _),← mul_zero (2 * cos t),← endpt]
      simp only [f,g,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [diffCos,add_mul,neg_mul,cos_add,cos_neg,sin_neg]
      ring
    rw [pair]
    refine ⟨(ig t).add (ig (-t)),?_⟩
    have st : sin t = 0 := sin_nat_mul_pi _
    rw [integral_add (ig t) (ig (-t)),zero t st,zero (-t) (by rw [sin_neg,st,neg_zero]),add_zero]
  let q (a : ℝ) := 2 * (f a)^2
  have eq : q = fun a => ∑ i, c i * (2 * cos (i.val*π*a) * f a) := by
    funext a
    change 2 * (f a)^2 = _
    rw [sq,← mul_assoc]
    conv_lhs => lhs; rhs; unfold f
    conv_lhs => lhs; rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have int (i : Fin n) := (gram i).1.const_mul (c i)
  have iq : Integrable q ρ := eq.symm ▸ (integrable_finsetSum _ fun i _ => int i)
  have z : (∫ a, q a ∂ρ) = 0 := by
    rw [eq,integral_finsetSum _ (fun i _ => int i)]
    exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul,(gram i).2,mul_zero]
  have zero := (integral_eq_zero_iff_of_nonneg (show 0 ≤ q from fun a => by
    unfold q; exact mul_nonneg zero_le_two (sq_nonneg _)) iq).mp z
  refine ⟨_,finite_cosine_zeros nz,?_⟩
  filter_upwards [supp,zero] with a ha h
  change 2 * (f a)^2 = 0 at h
  exact ⟨ha,sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left two_ne_zero)⟩

end Matheron.DoubleTilt
