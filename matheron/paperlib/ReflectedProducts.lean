import HalfPlane

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate BigOperators
noncomputable section
namespace Matheron.Liu

/-! Bounds for the finite products after reflection. We apply the
maximum principle before exhausting the zero multiset. -/

variable {f : ℂ → ℂ} {m : ℂ → ℕ} {R : ℝ}

def major (c : ℂ) (r : ℝ) : ℝ := 1 + 2 * |c.re| * r + ‖c‖^2 * r^2

theorem major_ge (c : ℂ) {r : ℝ} (hr : 0 ≤ r) : 1 ≤ major c r := by
  unfold major
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem norm_flip (c : ℂ) (r : ℝ) : ‖pairFlip c r‖ = major c r := by
  have eq : 1 + conj (oriented c) * r = conj (1 + oriented c * r) := by simp
  have re : (oriented c).re = |c.re| := by
    unfold oriented
    split
    · exact (abs_of_nonneg ‹_›).symm
    · rw [Complex.neg_re, abs_of_neg (not_le.mp ‹_›)]
  have no : ‖oriented c‖ = ‖c‖ := by unfold oriented; split <;> simp
  rw [pairFlip, eq, norm_mul, Complex.norm_conj, ← sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_add, Complex.normSq_one, Complex.normSq_eq_norm_sq, norm_mul,
    no, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, one_mul, Complex.conj_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, re, major]
  ring

theorem factors_opposite (c z : ℂ) :
    Complex.weierstrassFactor 1 (c*z) * Complex.weierstrassFactor 1 (c*(-z)) =
      pairBase c z := by
  rw [Complex.weierstrassFactor_one_left, Complex.weierstrassFactor_one_left,
    mul_neg, sub_neg_eq_add, mul_mul_mul_comm, ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero, mul_one, pairBase]

def partialPair (m : ℂ → ℕ) (s : Finset ℂ) (z : ℂ) :=
  ∏ a ∈ s, pairBase a⁻¹ z ^ m a

theorem Ray.pair_limit (hf : Ray f) (z : ℂ) :
    Tendsto (fun s => partialPair (mult f) s z) atTop (𝓝 (f z * f (-z))) := by
  have prod := (hf.sums.prod z).mul (hf.sums.prod (-z))
  rw [hf.reconstruct z, hf.reconstruct (-z), mul_mul_mul_comm,
    ← Complex.exp_add, mul_neg, add_neg_cancel, Complex.exp_zero, one_mul]
  have h : HasProd (fun a : ℂ => pairBase a⁻¹ z ^ mult f a)
      (canonical (mult f) z * canonical (mult f) (-z)) := by
    refine prod.congr_fun fun a => ?_
    rw [← mul_pow, factors_opposite]
  exact h

theorem Ray.pair_remainder (hf : Ray f) (s : Finset ℂ) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ ∀ z, f z * f (-z) = partialPair (mult f) s z * h z := by
  classical
  let a := fun x => if x ∈ s then mult f x else 0
  let b := fun x => if x ∈ s then 0 else mult f x
  have split : mult f = a + b := by ext x; simp [a,b]; split <;> simp
  have ha := hf.sums.mono (m := a) fun x => by unfold a; split <;> simp
  have hb := hf.sums.mono (m := b) fun x => by unfold b; split <;> simp
  refine ⟨fun z => canonical b z * canonical b (-z),
    hb.entire.mul (hb.entire.comp (differentiable_id.neg)), fun z => ?_⟩
  have fin (t : ℂ) : canonical a t =
      ∏ x ∈ s, Complex.weierstrassFactor 1 (x⁻¹*t) ^ mult f x := by
    unfold canonical
    rw [tprod_eq_prod (s := s) (fun x hx => by simp [a,hx])]
    exact Finset.prod_congr rfl fun x hx => by simp [a,hx]
  rw [hf.reconstruct z, hf.reconstruct (-z), mul_mul_mul_comm,
    ← Complex.exp_add, mul_neg, add_neg_cancel, Complex.exp_zero, one_mul]
  have both (t : ℂ) : canonical (mult f) t = canonical a t * canonical b t := by
    rw [split, canonical_add ha hb]
  rw [both z, both (-z), mul_mul_mul_comm, fin, fin, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun x _ => by rw [← mul_pow, factors_opposite]

/-- A two-sided Laplace growth bound, and non-vanishing on the real axis. -/
structure LaplaceRay (f : ℂ → ℂ) (R : ℝ) : Prop extends Ray f where
  growth : ∀ z, ‖f z‖ ≤ Real.exp (R * |z.re|)
  nonzero : ∀ r : ℝ, f r ≠ 0

def majorProd (m : ℂ → ℕ) (s : Finset ℂ) (r : ℝ) :=
  ∏ a ∈ s, major a⁻¹ r ^ m a

theorem LaplaceRay.finite_bound (hf : LaplaceRay f R) (s : Finset ℂ) {r : ℝ} (hr : 0 ≤ r) :
    majorProd (mult f) s r * ‖f r * f (-r)‖ ≤
      Real.exp (2 * R * r) * ‖partialPair (mult f) s r‖ := by
  obtain ⟨h, hd, he⟩ := hf.toRay.pair_remainder s
  let g := fun z : ℂ => h z * Complex.exp (-(2 * (R:ℂ)) * z)
  have gd : Differentiable ℂ g := by unfold g; fun_prop
  have good : UnitRight (fun z => partialPair (mult f) s z * g z) := by
    intro z hz
    dsimp only [g]
    rw [← mul_assoc, ← he, norm_mul, norm_mul, Complex.norm_exp]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul (hf.growth z) (hf.growth (-z)) (norm_nonneg _) (Real.exp_pos _).le)
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, Complex.neg_re, abs_neg, abs_of_nonneg hz,
      Real.exp_le_one_iff]
    simp [Complex.mul_re, Complex.mul_im]
    linarith
  have hflip := flip_finset s (fun a => a⁻¹) (mult f) gd good (r:ℂ) (by simpa)
  rw [norm_mul, norm_prod] at hflip
  simp only [norm_pow, norm_flip, g, norm_mul, Complex.norm_exp, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.re_ofNat,
    mul_zero, sub_zero, neg_mul, Real.exp_neg] at hflip
  have le : majorProd (mult f) s r * ‖h r‖ ≤ Real.exp (2*R*r) := by
    rw [← div_le_one (Real.exp_pos _), div_eq_mul_inv, mul_assoc]
    exact hflip
  rw [he, norm_mul, mul_left_comm, mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left le (norm_nonneg _)

theorem LaplaceRay.major_bound (hf : LaplaceRay f R) (s : Finset ℂ) {r : ℝ} (hr : 0 ≤ r) :
    majorProd (mult f) s r ≤ Real.exp (2 * R * r) := by
  have nz : 0 < ‖f r * f (-r)‖ :=
    norm_pos_iff.mpr (mul_ne_zero (hf.nonzero r) (by simpa using hf.nonzero (-r)))
  apply le_of_mul_le_mul_right _ nz
  apply ge_of_tendsto ((hf.toRay.pair_limit (r:ℂ)).norm.const_mul (Real.exp (2 * R * r)))
  filter_upwards [eventually_ge_atTop s] with t st
  refine le_trans (mul_le_mul_of_nonneg_right ?_ nz.le) (hf.finite_bound t hr)
  exact Finset.prod_le_prod_of_subset_of_one_le₀ st
    (fun a _ => pow_nonneg (zero_le_one.trans (major_ge _ hr)) _)
    (fun a _ _ => one_le_pow₀ (major_ge _ hr))

end Matheron.Liu
