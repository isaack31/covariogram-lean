import Coefficients
import RealRays

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate BigOperators
noncomputable section
namespace Matheron.Liu

/-! Cauchy estimates for each Taylor coefficient on the generic real
directions, followed by closure in the real subspace. -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "V" => E →L[ℝ] ℂ
local notation "P" => FormalMultilinearSeries ℂ (E →L[ℝ] ℂ) ℂ
variable {p q : FormalMultilinearSeries ℂ (E →L[ℝ] ℂ) ℂ}
  {S : Set (E →L[ℝ] ℂ)} {R : ℝ}

/-- The real directions in S must be dense among the real forms.
Density in the complex dual alone would not ensure this. -/
structure Generic (S : Set V) : Prop where
  dense : Dense S
  stable : ∀ v ∈ S, bar v ∈ S
  real_dense : ∀ u : V, bar u = u → u ∈ closure (S ∩ {v | bar v = v})

theorem derivative_bound {f : ℂ → ℂ} (ent : Differentiable ℂ f)
    (pos : 0 < R) (est : ∀ t : ℂ, ‖f t‖ ≤ Real.exp (R * ‖t‖))
    {n : ℕ} (hn : 0 < n) :
    ‖iteratedDeriv n f 0‖ ≤ (Real.exp 1 * R)^n := by
  have pn : (0 : ℝ) < n := by exact_mod_cast hn
  have le := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (c := 0) (C := Real.exp ((n:ℝ) * 1)) n (show 0 < (n:ℝ) / R by positivity)
    ent.diffContOnCl (fun z hz => by
      rw [mem_sphere, dist_zero_right] at hz
      refine (est z).trans (le_of_eq ?_)
      rw [hz, mul_div_cancel₀ _ pos.ne', mul_one])
  rw [Real.exp_nat_mul, div_pow, div_div_eq_mul_div] at le
  refine le.trans ?_
  have fac : (n.factorial:ℝ) ≤ (n:ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  rw [div_le_iff₀ (by positivity), mul_pow]
  convert mul_le_mul_of_nonneg_right fac (by positivity : 0 ≤ Real.exp 1 ^ n * R ^ n) using 1 <;> ring

theorem Matches.cauchy {u : V} {f : ℂ → ℂ} (h : Matches p u f)
    (ent : Differentiable ℂ f) (one : f 0 = 1) (pos : 0 < R)
    (est : ∀ t : ℂ, ‖f t‖ ≤ Real.exp (R * ‖u‖ * ‖t‖)) (n : ℕ) :
    ‖term p n u‖ ≤ (Real.exp 1 * R * ‖u‖)^n / n.factorial := by
  by_cases hn : n = 0
  · rw [h n]
    simp [hn, one]
  by_cases hu : u = 0
  · have eq : (0:ℂ) • u = u := by ext x; simp [hu]
    have zero := term_smul p n 0 u
    rw [eq, zero_pow hn, zero_mul] at zero
    rw [zero, norm_zero]
    positivity
  have d := derivative_bound ent (mul_pos pos (norm_pos_iff.mpr hu)) est (Nat.pos_of_ne_zero hn)
  rw [h n, norm_mul, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul, mul_assoc]
  exact div_le_div_of_nonneg_right d (by positivity)

theorem Generic.coefficients (g : Generic S)
    (onS : ∀ u ∈ S, bar u = u → ∀ n : ℕ, ‖term p n u‖ ≤ (R * ‖u‖)^n / n.factorial) :
    RealCoefficients (E := E) p R := by
  intro n u hu
  have c := continuousOn_univ.mp (term_analytic p n).continuousOn
  have closed : IsClosed {v : V | ‖term p n v‖ ≤ (R * ‖v‖)^n / n.factorial} :=
    isClosed_le c.norm (by fun_prop)
  refine closure_minimal (s := S ∩ {v | bar v = v}) ?_ closed (g.real_dense u hu)
  exact fun v hv => onS v hv.1 hv.2 n

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}

/-- No estimate on the interpolating polynomials is assumed. -/
theorem Generic.interpolate (hK : Body K) (hL : Body L) (g : Generic S)
    (jets : ∀ v ∈ S, Matches p v (first K L v) ∧ Matches q v (second K L v)) :
    Interpolates K L p q := by
  obtain ⟨B,hB⟩ := hK.compact.exists_bound_of_continuousOn
    (f := fun x => x) continuous_id.continuousOn
  let C := max B 1
  have pc : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have bd (x) (hx : x ∈ K) : ‖x‖ ≤ C := (hB x hx).trans (le_max_left _ _)
  refine ⟨⟨S, g.dense, g.stable, jets⟩, Real.exp 1 * (2 * C), by positivity,
    g.coefficients ?_, g.coefficients ?_⟩
  · intro u hs hu
    exact (jets u hs).1.cauchy ((ray_valid hK u).common_sum _).entire
      (canonical_zero _) (by positivity) (fun z => by
        rw [mul_assoc (2:ℝ) C]
        exact (real_products_bound hK hL hu bd z).1)
  · intro u hs hu
    exact (jets u hs).2.cauchy ((ray_valid hK u).rest_sum _).entire
      (canonical_zero _) (by positivity) (fun z => by
        rw [mul_assoc (2:ℝ) C]
        exact (real_products_bound hK hL hu bd z).2)

end Matheron.Liu
