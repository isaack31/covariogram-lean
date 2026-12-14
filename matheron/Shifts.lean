import Scaling
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.Operations

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}

/-! Bounds on the real Laplace axis. A and B are the logarithms of
the positive factors on the imaginary Fourier axis. The first and
second moment identities here precede the construction of the
potentials. The shifted inverse transforms p and q may change sign. -/

def Tilt (x u : E) : ℝ := Real.exp ⟪x, u⟫

/-- A real shifted family on the first body. Only square integrability,
the value at zero shift and the transform on the real axis are needed. -/
structure ShiftFamily (K : Set E) (A B : C(E, ℝ)) (p : E → E → ℝ) : Prop where
  zero : ∀ u ∈ K, p 0 u = 1
  first : ∀ x w, (∫ u in K, Tilt x u * p w u) = Real.exp (A (x+w) + B (x-w))
  square : ∀ w, IntegrableOn (fun u => (p w u)^2) K volume

/-- The weighted Plancherel identity. The two sides exchange roles
under swapping the argument and shift. -/
def WeightIdentity (K L : Set E) (p q : E → E → ℝ) : Prop :=
  ∀ x w : E, (∫ u in K, Tilt (2 • x) u * p w u ^ 2) =
    ∫ y in L, Tilt (2 • w) y * q x y ^ 2

theorem WeightIdentity.symm {p q : E → E → ℝ} (h : WeightIdentity K L p q) :
    WeightIdentity L K q p := fun w x => (h x w).symm

variable {A B : C(E, ℝ)} {p q : E → E → ℝ}

theorem ShiftFamily.laplace_eq (hK : Body K) (h : ShiftFamily K A B p) (x : E) :
    laplace K x = Real.exp (A x + B x) := by
  have eq := h.first x 0
  rw [add_zero, sub_zero] at eq
  rw [← eq]
  exact setIntegral_congr_fun hK.compact.measurableSet fun u hu => by
    rw [h.zero u hu, mul_one]
    rfl

private theorem tilt_integrable (hK : Body K) (x : E) :
    IntegrableOn (Tilt x) K volume :=
  (Real.continuous_exp.comp (innerSL ℝ x).continuous).continuousOn.integrableOn_compact
    hK.compact

private theorem weighted_square (hK : Body K) (h : ShiftFamily K A B p) (x w : E) :
    IntegrableOn (fun u => Tilt x u * p w u ^ 2) K volume := by
  have ct : Continuous (Tilt x) := Real.continuous_exp.comp (innerSL ℝ x).continuous
  obtain ⟨R, hr⟩ := hK.compact.exists_bound_of_continuousOn ct.continuousOn
  apply Integrable.mono' ((h.square w).norm.const_mul R)
    (ct.aestronglyMeasurable.mul (h.square w).1)
  filter_upwards [ae_restrict_mem hK.compact.measurableSet] with u hu
  change ‖Tilt x u * p w u ^ 2‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hr u hu) (norm_nonneg _)

/-- The square moment on the other body has total mass Z_K(x). -/
theorem ShiftFamily.mass (hK : Body K) (h : ShiftFamily K A B p)
    (weight : WeightIdentity K L p q) (x : E) :
    (∫ y in L, q x y ^ 2) = laplace K (2 • x) := by
  have eq := weight x 0
  simp only [smul_zero, Tilt, inner_zero_left, Real.exp_zero, one_mul] at eq
  rw [← eq]
  exact setIntegral_congr_fun hK.compact.measurableSet fun u hu => by rw [h.zero u hu]; simp

/-- Dominate the shifted quadratic integral by a single supporting plane. -/
theorem ShiftFamily.energy (hK : Body K) (hL : Body L) (h : ShiftFamily K A B p)
    {A' B' : C(E, ℝ)} (g : ShiftFamily L A' B' q) (weight : WeightIdentity K L p q)
    (x v : E) (t : ℝ) (ht : 0 ≤ t) :
    (∫ u in K, Tilt (2 • x) u * p (t • v) u ^ 2) ≤
      Real.exp (t * hL.support 0 v) ^ 2 * laplace K (2 • x) := by
  rw [weight x (t • v), ← h.mass hK weight x, ← integral_const_mul]
  apply setIntegral_mono_on (weighted_square hL g _ _) ((g.square x).const_mul _)
    hL.compact.measurableSet
  intro y hy
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have sup := hL.le_support 0 v hy
  rw [sub_zero] at sup
  rw [Tilt, two_smul, inner_add_left, real_inner_smul_left, pow_two, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (add_le_add (mul_le_mul_of_nonneg_left sup ht)
    (mul_le_mul_of_nonneg_left sup ht))

/-- The inequality 2 H p ≤ p² + H² replaces differentiation of
the weighted L² family. We use only the real first moment. -/
theorem ShiftFamily.upper (hK : Body K) (hL : Body L) (h : ShiftFamily K A B p)
    {A' B' : C(E, ℝ)} (g : ShiftFamily L A' B' q) (weight : WeightIdentity K L p q)
    (x v : E) (t : ℝ) (ht : 0 ≤ t) :
    A (x + t • v) + B (x - t • v) ≤ t * hL.support 0 v + (A x + B x) := by
  let H := Real.exp (t * hL.support 0 v)
  have hp : 0 < 2 * H := mul_pos (by norm_num) (Real.exp_pos _)
  have bound : (∫ u in K, Tilt x u * p (t • v) u ^ 2) ≤ H^2 * laplace K x := by
    have e := h.energy hK hL g weight ((2 : ℝ)⁻¹ • x) v t ht
    rw [two_smul, ← add_smul, show (2 : ℝ)⁻¹ + 2⁻¹ = 1 by norm_num, one_smul] at e
    exact e
  have int : IntegrableOn (fun u => Tilt x u * p (t • v) u) K volume := by
    by_contra null
    have eq := h.first x (t • v)
    rw [integral_undef null] at eq
    exact (Real.exp_pos _).ne eq
  have le : (∫ u in K, 2 * H * (Tilt x u * p (t • v) u)) ≤
      ∫ u in K, Tilt x u * p (t • v) u ^ 2 + H^2 * Tilt x u := by
    apply setIntegral_mono_on (int.const_mul _)
      ((weighted_square hK h x _).add ((tilt_integrable hK x).const_mul _))
      hK.compact.measurableSet
    intro u _
    have nonneg : 0 ≤ Tilt x u := (Real.exp_pos _).le
    rw [Pi.add_apply]
    linarith only [mul_nonneg nonneg (sq_nonneg (p (t • v) u - H))]
  rw [integral_const_mul, h.first, integral_add (weighted_square hK h x _)
    ((tilt_integrable hK x).const_mul _), integral_const_mul] at le
  apply Real.exp_le_exp.mp
  rw [Real.exp_add (t * hL.support 0 v), ← h.laplace_eq hK x]
  apply (mul_le_mul_iff_right₀ hp).mp
  change _ ≤ 2 * H * (H * laplace K x)
  change 2 * H * _ ≤ _ + H^2 * laplace K x at le
  linarith only [le, bound]


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Body.mem_of_le_support (hK : Body K) {x : E}
    (bd : ∀ v, ⟪x, v⟫ ≤ hK.support 0 v) : x ∈ K := by
  obtain ⟨y, hy, min⟩ := exists_norm_eq_iInf_of_complete_convex
    (hK.full.mono interior_subset) hK.compact.isComplete hK.convex x
  obtain ⟨w, hw, eq, _⟩ := hK.max_support 0 (x - y)
  have nearest := (norm_eq_iInf_iff_real_inner_le_zero hK.convex hy).mp min w hw
  have b := bd (x-y)
  change ⟪x, x-y⟫ ≤ supportValue K 0 (x-y) at b
  rw [eq, sub_zero, real_inner_comm (x-y) x] at b
  rw [inner_sub_right] at nearest
  have zero : ⟪x-y, x-y⟫ = 0 := by
    refine le_antisymm ?_ real_inner_self_nonneg
    rw [inner_sub_right]
    linarith
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp zero)).symm ▸ hy

/-- Gradient as a continuous vector field, via the Riesz isometry. -/
def derivativeField (A : C(E, ℝ)) (h : ContDiff ℝ 1 A) : C(E, E) :=
  ⟨fun x => (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ A x),
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (h.continuous_fderiv (by simp))⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem derivativeField_spec (A : C(E, ℝ)) (h : ContDiff ℝ 1 A) (x : E) :
    HasFDerivAt A (innerSL ℝ (derivativeField A h x)) x := by
  have e : innerSL ℝ (derivativeField A h x) = fderiv ℝ A x := by
    apply ContinuousLinearMap.ext
    intro v
    exact InnerProductSpace.toDual_symm_apply (x := v) (y := fderiv ℝ A x)
  rw [e]
  exact (h.differentiable (by simp) x).hasFDerivAt

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem smooth_diff (a : ContDiff ℝ 1 A) (b : ContDiff ℝ 1 B) :
    ContDiff ℝ 1 ⇑(A-B) := a.sub b

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem smooth_reflect (b : ContDiff ℝ 1 B) : ContDiff ℝ 1 ⇑(reflect B) :=
  b.comp contDiff_id.neg

private theorem slope_bound {f : ℝ → ℝ} {a R : ℝ} (d : HasDerivAt f a 0)
    (bound : ∀ t : ℝ, 0 ≤ t → f t ≤ t * R + f 0) : a ≤ R := by
  apply le_of_tendsto d.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  rw [zero_add, smul_eq_mul, inv_mul_le_iff₀ ht]
  exact sub_le_iff_le_add.mpr (bound t ht.le)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem posline {F : E → ℝ} {a : E →L[ℝ] ℝ} (x v : E) (da : HasFDerivAt F a x) :
    HasDerivAt (fun t : ℝ => F (x + t • v)) (a v) 0 := by
  have pa : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have da' : HasFDerivAt F a (x + (0 : ℝ) • v) := by simpa using da
  exact da'.comp_hasDerivAt (f := fun t : ℝ => x + t • v) 0 pa

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem negline {G : E → ℝ} {b : E →L[ℝ] ℝ} (x v : E) (db : HasFDerivAt G b x) :
    HasDerivAt (fun t : ℝ => G (x - t • v)) (b (-v)) 0 := by
  have pb : HasDerivAt (fun t : ℝ => x - t • v) (-v) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_sub x
  have db' : HasFDerivAt G b (x - (0 : ℝ) • v) := by simpa using db
  exact db'.comp_hasDerivAt (f := fun t : ℝ => x - t • v) 0 pb

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem directional_test {F G : E → ℝ} {a b : E →L[ℝ] ℝ}
    (x v : E) (da : HasFDerivAt F a x) (db : HasFDerivAt G b x) (R : ℝ)
    (bound : ∀ t : ℝ, 0 ≤ t → F (x + t • v) + G (x - t • v) ≤ t * R + (F x + G x)) :
    (a - b) v ≤ R := by
  change a v - b v ≤ R
  rw [sub_eq_add_neg, ← map_neg]
  apply slope_bound ((posline x v da).fun_add (negline x v db))
  intro t ht
  rw [zero_smul, add_zero, sub_zero]
  exact bound t ht

/-- A one-sided derivative of the log of the first moment gives the
support bound for every component of the gradient of A − B. -/
theorem ShiftFamily.field_mem (hK : Body K) (hL : Body L) (h : ShiftFamily K A B p)
    {A' B' : C(E, ℝ)} (g : ShiftFamily L A' B' q) (weight : WeightIdentity K L p q)
    (a : ContDiff ℝ 1 A) (b : ContDiff ℝ 1 B) (x : E) :
    derivativeField (A-B) (smooth_diff a b) x ∈ L := by
  apply hL.mem_of_le_support
  intro v
  have da := (a.differentiable (by simp) x).hasFDerivAt
  have db := (b.differentiable (by simp) x).hasFDerivAt
  change ⟪(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (⇑A - ⇑B) x), v⟫ ≤ _
  rw [InnerProductSpace.toDual_symm_apply, (da.sub db).fderiv]
  exact directional_test x v da db _ (h.upper hK hL g weight x v)

/-- The two log factors and the two real shifted inverse transforms.
For K use A,B. For L reverse the argument of B. -/
structure ShiftPair (K L : Set E) (A B : C(E, ℝ)) : Prop where
  smoothA : ContDiff ℝ 1 A
  smoothB : ContDiff ℝ 1 B
  shifts : ∃ p q, ShiftFamily K A B p ∧ ShiftFamily L A (reflect B) q ∧ WeightIdentity K L p q

/-- The field on the K side takes its values in L, and conversely. -/
theorem ShiftPair.gradients (hK : Body K) (hL : Body L) (h : ShiftPair K L A B) :
    GradientIn K (A - reflect B) ∧ GradientIn L (A - B) := by
  obtain ⟨p, q, k, l, w⟩ := h.shifts
  exact ⟨⟨_, l.field_mem hL hK k w.symm h.smoothA (smooth_reflect h.smoothB),
    derivativeField_spec _ _⟩, ⟨_, k.field_mem hK hL l w h.smoothA h.smoothB,
    derivativeField_spec _ _⟩⟩

/-- The correction is forced by the common logarithmic factorization. -/
theorem ShiftPair.common (hK : Body K) (hL : Body L) (h : ShiftPair K L A B) :
    ∃ χ : E → ℝ, (∀ x, χ (-x) = χ x) ∧
      (∀ x, (A - reflect B) x = Real.log (laplace K x) + χ x) ∧
      ∀ x, (A - B) x = Real.log (laplace L x) + χ x := by
  obtain ⟨_, _, k, l, _⟩ := h.shifts
  refine ⟨fun x => -(B x + B (-x)), ?_, ?_, ?_⟩
  · intro x
    simp only [neg_neg, add_comm (B (-x)) (B x)]
  · intro x
    rw [k.laplace_eq hK, Real.log_exp, ContinuousMap.sub_apply, reflect_apply]
    ring
  · intro x
    rw [l.laplace_eq hL, Real.log_exp, ContinuousMap.sub_apply, reflect_apply]
    ring

end Matheron
