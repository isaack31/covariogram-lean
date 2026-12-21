import WeightHypograph

/-! A bounded affine exponent gives three positive concave weights with
a uniform bound. The quadratic term cancels the Taylor remainders at
the barycentre, including for complex exponents. -/
open Set
noncomputable section
namespace Matheron.Contact.Tangential

private def curvature (L : ℝ) := Real.exp L * Real.exp (2*L)

private theorem remainder {L : ℝ} {z m : ℂ} (hz : ‖z‖ ≤ L) (hm : ‖m‖ ≤ L) :
    ‖Complex.exp z - Complex.exp m - Complex.exp m * (z-m)‖ ≤
      curvature L * ‖z-m‖^2 := by
  have t := Complex.norm_exp_sub_sum_le_norm_mul_exp (z-m) 2
  rw [Finset.sum_range_succ,Finset.sum_range_one] at t
  simp only [pow_zero,pow_one,Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,div_one] at t
  have e : Complex.exp z - Complex.exp m - Complex.exp m * (z-m) =
      Complex.exp m * (Complex.exp (z-m) - (1+(z-m))) := by
    rw [mul_sub _ (Complex.exp (z-m)),← Complex.exp_add,show m+(z-m)=z by abel]
    ring
  have b : ‖z-m‖ ≤ 2*L := (norm_sub_le _ _).trans (by linarith)
  rw [e,norm_mul]
  exact (mul_le_mul ((Complex.norm_exp_le_exp_norm m).trans (Real.exp_le_exp.mpr hm))
    (t.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr b) (sq_nonneg _)))
    (norm_nonneg _) (Real.exp_pos _).le).trans (le_of_eq (by unfold curvature; ring))

private theorem variance {a b : ℝ} (s : a+b=1) {x y m : ℂ} (e : a • x + b • y = m) :
    a*‖x-m‖^2 + b*‖y-m‖^2 = a*‖x‖^2 + b*‖y‖^2 - ‖m‖^2 := by
  have r := congrArg Complex.re e
  have i := congrArg Complex.im e
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul] at r i ⊢
  linear_combination (m.re^2 + m.im^2)*s - 2*m.re*r - 2*m.im*i

private theorem jensen {L a b : ℝ} {x y m : ℂ}
    (hx : ‖x‖ ≤ L) (hy : ‖y‖ ≤ L) (hm : ‖m‖ ≤ L)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (s : a+b=1) (e : a • x + b • y = m) :
    ‖a • Complex.exp x + b • Complex.exp y - Complex.exp m‖ ≤
      curvature L * (a*‖x‖^2 + b*‖y‖^2 - ‖m‖^2) := by
  let err (z : ℂ) := Complex.exp z - Complex.exp m - Complex.exp m * (z-m)
  have lin : a • (x-m) + b • (y-m) = (0:ℂ) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,e,← add_smul,s,one_smul,sub_self]
  have eq : a • Complex.exp x + b • Complex.exp y - Complex.exp m =
      a • err x + b • err y := by
    unfold err
    rw [smul_sub,smul_sub,smul_sub,smul_sub,sub_add_sub_comm,sub_add_sub_comm,
      ← add_smul,s,one_smul,← mul_smul_comm,← mul_smul_comm,← mul_add,lin,mul_zero,sub_zero]
  rw [eq,← variance s e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left (remainder hx hm) ha)
    (mul_le_mul_of_nonneg_left (remainder hy hm) hb)).trans (le_of_eq (by ring))

def weightCeiling (L : ℝ) := 1 + 2 * Real.exp L + curvature L * L^2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {V : E →ᴬ[ℝ] ℂ} {L : ℝ}

def GoodWeight (K : Set E) (M : ℝ) (g : E → ℝ) :=
  Continuous g ∧ ConcaveOn ℝ K g ∧ ∀ x ∈ K, g x ∈ Icc 1 M

private def roof (V : E →ᴬ[ℝ] ℂ) (L : ℝ) (A : ℂ →L[ℝ] ℝ) (x : E) :=
  1 + Real.exp L + curvature L * (L^2 - ‖V x‖^2) + A (Complex.exp (V x))

private theorem good_roof (k : Convex ℝ K) (bd : ∀ x ∈ K, ‖V x‖ ≤ L)
    (A : ℂ →L[ℝ] ℝ) (hA : ∀ z, |A z| ≤ ‖z‖) :
    GoodWeight K (weightCeiling L) (roof V L A) := by
  refine ⟨by unfold roof; fun_prop, ⟨k,?_⟩,?_⟩
  · intro x hx y hy a b ha hb s
    have e : a • V x + b • V y = V (a • x + b • y) :=
      (Convex.combo_affine_apply (f := V.toAffineMap) s).symm
    have d := (le_abs_self _).trans ((hA _).trans
      (jensen (bd _ hx) (bd _ hy) (bd _ (k hx hy ha hb s)) ha hb s e))
    rw [map_sub,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at d
    unfold roof
    rw [smul_eq_mul,smul_eq_mul]
    linear_combination d + (1 + Real.exp L + curvature L * L^2)*s
  intro x hx
  have b := bd x hx
  have z := abs_le.mp ((hA _).trans ((Complex.norm_exp_le_exp_norm _).trans
    (Real.exp_le_exp.mpr b)))
  have p : 0 ≤ curvature L := by unfold curvature; positivity
  unfold roof weightCeiling
  exact ⟨by linarith only [z.1,mul_nonneg p (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) b 2))],
    by linarith only [z.2,mul_nonneg p (sq_nonneg ‖V x‖)]⟩

/-- The same three coefficients work for every exponent and every cut. -/
theorem exponential_weights (k : Convex ℝ K) (bd : ∀ x ∈ K, ‖V x‖ ≤ L) :
    ∃ g₀ g₁ g₂ : E → ℝ, GoodWeight K (weightCeiling L) g₀ ∧
      GoodWeight K (weightCeiling L) g₁ ∧ GoodWeight K (weightCeiling L) g₂ ∧
      ∀ x, Complex.I * Complex.exp (V x) =
        (1-Complex.I) * (g₀ x:ℂ) + Complex.I * (g₁ x:ℂ) - (g₂ x:ℂ) := by
  refine ⟨_,_,_,good_roof k bd 0 (by simp),good_roof k bd Complex.reCLM Complex.abs_re_le_norm,
    good_roof k bd Complex.imCLM Complex.abs_im_le_norm,fun x => ?_⟩
  let z := Complex.exp (V x)
  let r := 1 + Real.exp L + curvature L * (L^2 - ‖V x‖^2)
  change Complex.I * z =
    (1-Complex.I) * ((r+0:ℝ):ℂ) + Complex.I * ((r+z.re:ℝ):ℂ) - ((r+z.im:ℝ):ℂ)
  rw [add_zero r,Complex.ofReal_add r z.re,Complex.ofReal_add r z.im]
  conv_lhs => rw [← Complex.re_add_im z]
  linear_combination ((z.im:ℂ)) * Complex.I_sq

end Matheron.Contact.Tangential
