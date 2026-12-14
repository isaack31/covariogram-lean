import CommonMoments

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate BigOperators
noncomputable section
namespace Matheron.Liu

/-! The remaining analytic input: for each k ≥ 2 the reciprocal power
sum of the common zeros on generic lines is represented near zero by an
analytic function. Each k may have its own domain of convergence. -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "V" => E →L[ℝ] ℂ

theorem monomial_coefficient {F : V → ℂ}
    {p : FormalMultilinearSeries ℂ (E →L[ℝ] ℂ) ℂ} (h : HasFPowerSeriesAt F p 0)
    (v : V) (n : ℕ) {c : ℂ} (he : ∀ᶠ t : ℂ in 𝓝 0, F (t • v) = t^n * c) :
    term p n v = c := by
  have a := matches_of_germ (f := fun t => t^n * c) h he n
  rw [iteratedDeriv_mul_const_field (fun t : ℂ => t^n), iteratedDeriv_fun_pow_zero,
    ite_eq_left rfl, inv_mul_cancel_left₀ (by exact_mod_cast Nat.factorial_ne_zero n)] at a
  exact a

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}

def commonSum (K L : Set E) (n : ℕ) (v : V) :=
  powerMoment (common (ray K v) (ray L v)) n

theorem common_summable (hK : Body K) (L : Set E) (v : V) (n : ℕ) :
    Summable (fun a : ℂ => (common (ray K v) (ray L v) a : ℂ) * (a⁻¹)^(n+2)) := by
  let m := common (ray K v) (ray L v)
  have f := ray_valid hK v
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp
    (f.entire.continuous.continuousAt.preimage_mem_nhds
      (isOpen_ne.mem_nhds (show ray K v 0 ≠ 0 by rw [f.at_zero]; norm_num)))
  have sq : SquareSum m := f.common_sum _
  apply Summable.of_norm_bounded (sq.mul_right ((r⁻¹)^n))
  intro a
  change ‖(m a : ℂ) * (a⁻¹)^(n+2)‖ ≤ (m a : ℝ) * ‖a⁻¹‖^2 * (r⁻¹)^n
  by_cases ha : m a = 0
  · simp [ha]
  have low : r ≤ ‖a‖ := by
    by_contra! e
    have ne : ray K v a ≠ 0 := h (by simpa using e : a ∈ ball (0:ℂ) r)
    have z : m a ≤ mult (ray K v) a := min_le_left _ _
    rw [f.mult_eq, analyticOrderAt_eq_zero.mpr (Or.inr ne)] at z
    exact ha (Nat.eq_zero_of_le_zero z)
  rw [norm_mul, Complex.norm_natCast, norm_pow, pow_add, mul_comm (‖a⁻¹‖ ^ n), ← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [norm_inv]
  exact pow_le_pow_left₀ (by positivity) ((inv_le_inv₀ (hr.trans_le low) hr).mpr low) _

theorem mult_smul (hK : Body K) (v : V) {t : ℂ} (ht : t ≠ 0) (a : ℂ) :
    mult (ray K (t • v)) a = mult (ray K v) (a*t) := by
  have same : ray K (t • v) = ray K v ∘ (fun z => z*t) := by
    funext z
    simp only [Function.comp_apply, ray, smul_smul]
  have d : HasDerivAt (fun z : ℂ => z*t) t a := by
    simpa only [one_mul] using (hasDerivAt_id' a).mul_const t
  rw [(ray_valid hK _).mult_eq, (ray_valid hK _).mult_eq, same,
    analyticOrderAt_comp_of_deriv_ne_zero (by fun_prop) (by rwa [d.deriv])]

theorem commonSum_smul (hK : Body K) (hL : Body L) (v : V)
    (n : ℕ) (hn : 0 < n) (t : ℂ) :
    commonSum K L n (t • v) = t^n * commonSum K L n v := by
  by_cases ht : t = 0
  · have zz : (0 : ℂ) • v = 0 := by ext x; simp
    rw [ht,zz,zero_pow hn.ne',zero_mul]
    have zero (a : ℂ) : mult (ray K (0:V)) a = 0 := by
      have e : ray K (0:V) a = 1 := by
        have ax : a • (0:V) = 0 := by ext x; simp
        have o := ray_zero hK (0:V)
        rw [ray, show (0:ℂ) • (0:V) = 0 by ext x; simp] at o
        rw [ray, ax, o]
      rw [(ray_valid hK _).mult_eq,
        analyticOrderAt_eq_zero.mpr (Or.inr (by rw [e]; norm_num))]
      rfl
    simp [commonSum,powerMoment,common,zero]
  unfold commonSum powerMoment
  rw [← (Equiv.mulRight₀ t ht).tsum_eq
    (fun a : ℂ => (common (ray K v) (ray L v) a : ℂ) * (a⁻¹)^n), ← tsum_mul_left]
  refine tsum_congr fun a => ?_
  change _ = t^n * ((common (ray K v) (ray L v) (a*t) : ℂ) * ((a*t)⁻¹)^n)
  unfold common
  rw [mult_smul hK v ht, mult_smul hL v ht, mul_inv_rev, mul_left_comm (t^n),
    ← mul_pow, ← mul_assoc, mul_inv_cancel₀ ht, one_mul]

def RegularMoments (K L : Set E) : Prop :=
  ∃ S : Set V, Generic S ∧ ∀ n : ℕ, 2 ≤ n →
    ∃ F : V → ℂ, AnalyticAt ℂ F 0 ∧
      ∀ v ∈ S, ∀ᶠ t : ℂ in 𝓝 0, F (t • v) = commonSum K L n (t • v)

theorem RegularMoments.polynomials (hK : Body K) (hL : Body L)
    (h : RegularMoments K L) : CommonMoments K L := by
  obtain ⟨S,gen,reg⟩ := h
  have ex (n : ℕ) : ∃ f : ContinuousMultilinearMap ℂ (fun _ : Fin n => V) ℂ,
      ∀ v ∈ S, f (fun _ => v) =
        if 2 ≤ n then -(commonSum K L n v / (n:ℂ)) else 0 := by
    by_cases hn : 2 ≤ n
    · obtain ⟨F, ⟨p,hp⟩,agree⟩ := reg n hn
      refine ⟨(-(n:ℂ)⁻¹) • p n, fun v hv => ?_⟩
      have eq := monomial_coefficient hp v n (c := commonSum K L n v)
        ((agree v hv).mono fun t ht => ht.trans (commonSum_smul hK hL v n (by omega) t))
      rw [ite_eq_left hn, smul_apply, smul_eq_mul, ← show term p n v = p n (fun _ => v) from rfl, eq,
        neg_mul, div_eq_inv_mul]
    · exact ⟨0,fun _ _ => by rw [ite_eq_right hn]; rfl⟩
  choose p hp using ex
  refine ⟨S,p,gen,fun v hv => ?_⟩
  unfold LogMoments term
  simp only [hp _ v hv, commonSum]
  simp

theorem RegularMoments.factorization (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (h : RegularMoments K L) :
    ∃ A B, Factorization K L A B :=
  (h.polynomials hK hL).factorization hK hL eq

/-- Conversely the homogeneous polynomials are local representatives.
This identifies exactly the remaining interpolation requirement. -/
theorem CommonMoments.regular (hK : Body K) (hL : Body L)
    (h : CommonMoments K L) : RegularMoments K L := by
  obtain ⟨S, p, gen, jets⟩ := h
  refine ⟨S,gen,fun n hn => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hn
  let k := j + 2
  refine ⟨fun v => -(k:ℂ) * term p k v,
    analyticAt_const.mul (term_analytic p k 0 (mem_univ _)), fun v hv => ?_⟩
  apply Eventually.of_forall
  intro t
  have hk : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by unfold k; omega)
  change -(k:ℂ) * term p k (t • v) = commonSum K L k (t • v)
  have he : term p k v = -(commonSum K L k v / (k:ℂ)) := (jets v hv).2.2 j
  rw [term_smul, he, commonSum_smul hK hL v k (by unfold k; omega)]
  field_simp

end Matheron.Liu
