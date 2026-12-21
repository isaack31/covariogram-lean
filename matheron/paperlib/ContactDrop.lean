import PairedRows
import FiniteRays
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! A real row is a nonnegative limit. Dividing by the original
axis polynomial removes the sign of the reversing power on the
negative half-line. At a zero the quotient has zero derivative. -/
open Set Filter Polynomial
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Liu
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
variable {K : Set E} {i j : V} {f g Z : V → ℂ} {p q : E} {n l : ℕ} {P : ℂ → ℂ[X]}

private theorem at_minimum {F : ℝ → ℂ} (d : DifferentiableAt ℝ F 0) (z : F 0 = 0)
    (pos : ∀ x, ∃ r : ℝ, 0 ≤ r ∧ F x = r) :
    Tendsto (fun t : ℝ => (t:ℂ) * F t⁻¹) atTop (𝓝 0) := by
  let G (x : ℝ) := (F x).re
  have real (x : ℝ) : (G x : ℂ) = F x := by
    obtain ⟨r,_,e⟩ := pos x
    simp [G,e]
  have min : IsLocalMin G 0 := by
    refine Eventually.of_forall fun x => ?_
    obtain ⟨r,hr,e⟩ := pos x
    simpa [G,z,e] using hr
  have dg : DifferentiableAt ℝ G 0 := Complex.reCLM.differentiableAt.comp 0 d
  have sl := dg.hasDerivAt.tendsto_slope_zero
  rw [min.deriv_eq_zero] at sl
  have ip : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact inv_ne_zero ht.ne'
  have lim := (Complex.continuous_ofReal.tendsto 0).comp (sl.comp ip)
  rw [Complex.ofReal_zero] at lim
  refine lim.congr fun t => ?_
  have h : G 0 = 0 := by simp [G,z]
  simp only [Function.comp_apply,zero_add,h,sub_zero,inv_inv,smul_eq_mul,Complex.ofReal_mul,real]

private theorem at_real_axis (sb : ShiftBound f) (p x : E) :
    ∃ r : ℝ, 0 < r ∧ recentered f p (axis x) = r := by
  obtain ⟨A,ax,_⟩ := sb
  refine ⟨Real.exp (A x - ⟪x,p⟫),Real.exp_pos _,?_⟩
  rw [recentered,ax,Complex.ofReal_exp,Complex.ofReal_exp,← Complex.exp_add,
    Complex.ofReal_sub,sub_eq_add_neg]
  rfl

theorem TiltRow.nonnegative (row : TiltRow K f g p q i j n l 0 Z P)
    (hK : Body K) (sb : ShiftBound f) (ri : ∃ x, i = axis x) (rj : ∃ y, j = axis y)
    (s : ℝ) : ∃ a : ℝ, 0 ≤ a ∧ (P 0).eval (s:ℂ) = a := by
  obtain ⟨x,rfl⟩ := ri
  obtain ⟨y,rfl⟩ := rj
  let w (t : ℝ) := (t:ℂ) • axis y
  let H (t : ℝ) := (t:ℂ)^l * Complex.exp (w t (p+q)) / exponentialTransform K (w t) *
    recentered f p ((s:ℂ) • axis x + (0:ℂ) • (0:V) + w t)
  have lim : Tendsto H atTop (𝓝 ((P 0).eval (s:ℂ))) := row.limit s 0
  have sign : ∀ᶠ t in atTop, ∃ r : ℝ, 0 ≤ r ∧ H t = r := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    obtain ⟨b,hb,ab⟩ := at_real_axis sb p (s • x + t • y)
    refine ⟨t^l * Real.exp ⟪t • y,p+q⟫ / laplace K (t • y) * b,
      (mul_pos (div_pos (mul_pos (pow_pos ht _) (Real.exp_pos _)) (hK.laplace_pos _)) hb).le,?_⟩
    unfold H w
    have zs : (0:ℂ) • (0:V) = 0 := by ext1 z; exact zero_mul _
    rw [zs,add_zero,axis_scale,axis_scale,← map_add,ab,real_normalizer]
    simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_exp]
    rfl
  have re := (Complex.continuous_re.tendsto _).comp lim
  refine ⟨_,ge_of_tendsto re ?_,tendsto_nhds_unique lim ?_⟩
  · filter_upwards [sign] with t h
    obtain ⟨r,hr,e⟩ := h
    simpa [e] using hr
  · refine ((Complex.continuous_ofReal.tendsto _).comp re).congr' ?_
    filter_upwards [sign] with t h
    obtain ⟨r,_,e⟩ := h
    simp [e]

/-- At zero transverse frequency the leading coefficient cannot drop
by exactly one degree. This works even if every transverse jet drops. -/
theorem TiltRow.flat (row : TiltRow K f g p q i j n l 0 Z P)
    (hK : Body K) (sb : ShiftBound f) (ri : ∃ x, i = axis x) (rj : ∃ y, j = axis y)
    (af : Along (recentered f p) i n) (nf : lineJet (recentered f p) n i 0 ≠ 0)
    (zero : (P 0).coeff n = 0) :
    Tendsto (fun t : ℝ => (t:ℂ) * revSum (P 0).coeff n t⁻¹) atTop (𝓝 0) := by
  let A := revSum (P 0).coeff n
  let B (x : ℝ) := reversedJet (recentered f p) i n x 0
  have da : DifferentiableAt ℝ A 0 := by unfold A revSum; fun_prop
  have db : DifferentiableAt ℝ B 0 := by unfold B reversedJet revSum; fun_prop
  have nz : B 0 ≠ 0 := by
    unfold B
    rw [reversedJet_zero]
    exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) nf
  have az : A 0 = 0 := (revSum_zero _ _).trans zero
  have flat := at_minimum (da.div db nz) (by simp [az]) (by
    intro x
    by_cases h : x = 0
    · exact ⟨0,le_rfl,by simp [h,az]⟩
    obtain ⟨r,hr,ax⟩ := row.nonnegative hK sb ri rj x⁻¹
    obtain ⟨v,rfl⟩ := ri
    obtain ⟨b,hb,bx⟩ := at_real_axis sb p (x⁻¹ • v)
    have ea : A x * (↑(x⁻¹):ℂ)^n = r := by
      simpa only [inv_inv,A,← ax,eval_eq_sum_range' (Nat.lt_succ_of_le (row.degree 0))]
        using revSum_recover (P 0).coeff n (inv_ne_zero h)
    have eb : B x * (↑(x⁻¹):ℂ)^n = b := by
      simpa only [inv_inv,B,zero_add,axis_scale,bx] using af.recover 0 (inv_ne_zero h)
    refine ⟨r/b,div_nonneg hr hb.le,?_⟩
    rw [Complex.ofReal_div,← ea,← eb,mul_div_mul_right _ _ (pow_ne_zero n
      (Complex.ofReal_ne_zero.mpr (inv_ne_zero h)))]
    rfl)
  have tend := flat.mul (db.continuousAt.tendsto.comp (tendsto_inv_atTop_zero (𝕜 := ℝ)))
  rw [zero_mul] at tend
  refine tend.congr' ?_
  filter_upwards [(db.continuousAt.tendsto.comp
    (tendsto_inv_atTop_zero (𝕜 := ℝ))).eventually_ne nz] with t ht
  change (t:ℂ) * (A t⁻¹ / B t⁻¹) * B t⁻¹ = (t:ℂ) * A t⁻¹
  change B t⁻¹ ≠ 0 at ht
  rw [mul_assoc,div_mul_cancel₀ _ ht]

theorem revSum_pred {a : ℕ → ℂ} {d : ℕ} (z : a d = 0)
    {t : ℝ} (ht : t ≠ 0) :
    (t:ℂ) * revSum a d t⁻¹ = revSum a (d-1) t⁻¹ := by
  cases d with
  | zero => simp [revSum,z]
  | succ d =>
    rw [Nat.succ_sub_one]
    apply mul_right_cancel₀ (pow_ne_zero d (Complex.ofReal_ne_zero.mpr ht))
    rw [mul_comm (t:ℂ),mul_assoc,← pow_succ',revSum_recover _ _ ht,
      revSum_recover _ _ ht,Finset.sum_range_succ,z,zero_mul,add_zero]

/-- At a zero of a nonnegative real row, the first possible
nonzero term after reversal is the quadratic term. -/
theorem TiltRow.quadratic (row : TiltRow K f g p q i j n l 0 Z P)
    (hK : Body K) (sb : ShiftBound f) (ri : ∃ x, i = axis x) (rj : ∃ y, j = axis y)
    (af : Along (recentered f p) i n) (nf : lineJet (recentered f p) n i 0 ≠ 0)
    (zero : (P 0).coeff n = 0) :
    (P 0).coeff (n-1) = 0 ∧ Tendsto
      (fun t : ℝ => (t:ℂ)^2 * revSum (P 0).coeff n t⁻¹) atTop (𝓝 ((P 0).coeff (n-1-1))) := by
  let A := (P 0).coeff
  have limA (k : ℕ) : Tendsto (fun t : ℝ => revSum A k t⁻¹) atTop (𝓝 (A k)) := by
    have hc : Continuous (revSum A k) := by unfold revSum; fun_prop
    simpa only [Function.comp_def,revSum_zero] using
      ((hc.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ)))
  have flat := row.flat hK sb ri rj af nf zero
  have z : A (n-1) = 0 := by
    refine tendsto_nhds_unique (limA _) (flat.congr' ?_)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact revSum_pred zero ht.ne'
  refine ⟨z,(limA _).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change revSum A _ _ = (t:ℂ)^2 * revSum A n t⁻¹
  rw [sq,mul_assoc,revSum_pred (show A n = 0 from zero) ht.ne',revSum_pred z ht.ne']

end Matheron.Liu
