import BandProducts

/-! A normalized Laplace transform with a pair of zeros in each band
has no room for any off-axis quartet. This finite-product argument
uses the two-sided growth estimate, without a zero-counting asymptotic. -/
open Filter Finset Matheron.Liu
open scoped Real Topology ComplexConjugate
noncomputable section
namespace Matheron.DoubleTilt

variable {f : ℂ → ℂ} {r : ℕ → ℝ} {t : ℝ}

private theorem lower_term (h : LaplaceRay f 1) (ht : 0 < t)
    {z : ℂ} (root : f z = 0) : 1 + (t / ‖z‖)^2 ≤ major z⁻¹ t ^ mult f z := by
  have pos : 1 ≤ mult f z := by
    rw [h.toRay.mult_eq]
    exact ENat.toNat_pos ((h.entire.analyticAt z).analyticOrderAt_ne_zero.mpr root)
      (h.toRay.finite z)
  refine le_trans ?_ (pow_le_pow_right₀ (major_ge _ ht.le) pos)
  rw [pow_one,major,norm_inv,div_eq_inv_mul,mul_pow]
  exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _

private theorem floor_pair (h : LaplaceRay f 1) (ht : 0 < t) (b : InBands r)
    (pairs : ∀ j, f (imaginary (r j)) = 0 ∧ f (-imaginary (r j)) = 0) (N : ℕ) :
    (∏ j ∈ range N, band t (j+2))^2 ≤ majorProd (mult f) (sites r N) t := by
  rw [majorProd,b.prod,sq,← prod_mul_distrib]
  refine prod_le_prod₀ (fun j _ => mul_self_nonneg _) fun j _ => ?_
  have step {z : ℂ} (nz : ‖z‖ = π*r j) (root : f z = 0) :
      band t (j+2) ≤ major z⁻¹ t ^ mult f z := by
    refine le_trans (band_le ht.le (b.pos j) (b j).2.le) ?_
    have e := lower_term h ht root
    rwa [nz,← div_div] at e
  have sz : ‖imaginary (r j)‖ = π*r j := by
    rw [imaginary,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
      Real.norm_of_nonneg (mul_pos Real.pi_pos (b.pos j)).le]
  exact mul_le_mul (step sz (pairs j).1) (step (by rw [norm_neg,sz]) (pairs j).2)
    (band_pos _ _).le (zero_le_one.trans (one_le_pow₀ (major_ge _ ht.le)))

private theorem quartet_bound (h : LaplaceRay f 1) (ht : 0 < t) {R : ℝ}
    (q : Finset ℂ) (card : q.card = 4) (info : ∀ z ∈ q, ‖z‖ = R ∧ f z = 0) :
    (t / R)^8 ≤ majorProd (mult f) q t := by
  rw [show 8 = 2*4 from rfl,pow_mul,← card,← prod_const,majorProd]
  refine prod_le_prod₀ (fun _ _ => sq_nonneg _) fun z hz => ?_
  have v := lower_term h ht (info z hz).2
  rw [(info z hz).1] at v
  exact le_trans (le_add_of_nonneg_left zero_le_one) v

theorem no_quartet (h : LaplaceRay f 1) (b : InBands r)
    (pairs : ∀ j, f (imaginary (r j)) = 0 ∧ f (-imaginary (r j)) = 0)
    {R : ℝ} (p : 0 < R) (q : Finset ℂ) (card : q.card = 4)
    (info : ∀ z ∈ q, z.re ≠ 0 ∧ ‖z‖ = R ∧ f z = 0) : False := by
  obtain ⟨t,ht,gt⟩ := quartet_cost p
  apply gt.not_ge
  apply le_of_tendsto (((euler_tail ht).pow 2).const_mul ((t/R)^8))
  refine Eventually.of_forall fun N => ?_
  have dis : Disjoint q (sites r N) :=
    disjoint_left.mpr fun z hz hmem => (info z hz).1 (sites_re hmem)
  have bd := h.major_bound (q ∪ sites r N) ht.le
  rw [mul_one,majorProd,prod_union dis] at bd
  have step := mul_le_mul (quartet_bound h ht q card (fun z hz => (info z hz).2))
    (floor_pair h ht b pairs N) (sq_nonneg _)
    (prod_nonneg fun _ _ => pow_nonneg (zero_le_one.trans (major_ge _ ht.le)) _)
  simp only [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (step.trans bd) (sq_nonneg _)

/-- Evenness and conjugation turn a single off-axis root into a quartet. -/
theorem only_imaginary (h : LaplaceRay f 1) (even : ∀ z, f (-z) = f z)
    (real : ∀ z, f (conj z) = conj (f z)) (b : InBands r)
    (roots : ∀ j, f (imaginary (r j)) = 0) {z : ℂ} (root : f z = 0) :
    z.re = 0 := by
  by_contra x
  have y : z.im ≠ 0 := by
    intro hy
    exact h.nonzero z.re ((congrArg f (show (z.re:ℂ) = z by apply Complex.ext <;> simp [hy])).trans root)
  have nz : 0 < ‖z‖ := norm_pos_iff.mpr (fun e => x (by rw [e]; rfl))
  have pairs (j) : f (imaginary (r j)) = 0 ∧ f (-imaginary (r j)) = 0 :=
    ⟨roots j,(even _).trans (roots j)⟩
  apply no_quartet h b pairs nz {z,-z,conj z,-conj z}
  · have a : z ≠ -z := by intro e; have := congrArg Complex.re e; simp at this; apply x; linarith
    have d : z ≠ conj z := by intro e; have := congrArg Complex.im e; simp at this; apply y; linarith
    have c : z ≠ -conj z := by intro e; have := congrArg Complex.re e; simp at this; apply x; linarith
    have e : -z ≠ conj z := by intro he; exact c (by rw [← he,neg_neg])
    have g : conj z ≠ -conj z := by intro he; exact a (by simpa using congrArg (conj : ℂ → ℂ) he)
    simp [card_insert_of_notMem,a,c,d,e,g]
  · intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl <;> simp [even,real,root,x]

end Matheron.DoubleTilt
