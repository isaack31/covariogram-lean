import FirstRows
import OrderQuotient
import TransverseRows

/-! No independent order assumption is needed on the leading coefficient.
Interpolate whole rows, clearing the finitely many jet denominators.
If the degree never drops, the top coefficient is a single exponential. -/
open Set Filter Polynomial TauCeti
open scoped Topology
noncomputable section
namespace Matheron.Liu
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
variable {K L : Set E} {f g Z : V → ℂ} {i j : V} {p q : E} {d l : ℕ}

theorem finiteType_of_tilt (hK : Body K) (real : ∃ y, j = axis y)
    (lim : ∀ v, Tendsto (fun t => shiftedTilt K j t v) atTop (𝓝 (Z v))) :
    FiniteType Z := by
  obtain ⟨y,rfl⟩ := real
  obtain ⟨R,b⟩ := hK.compact.exists_bound_of_continuousOn (continuous_id.continuousOn)
  refine ⟨1,|R|,zero_le_one,abs_nonneg _,fun v => ?_⟩
  rw [one_mul]
  apply le_of_tendsto (lim v).norm
  refine Eventually.of_forall fun t => shiftedTilt_le hK y t v ?_
  intro x hx
  rw [Complex.norm_exp,mul_comm]
  exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ((v.le_opNorm x).trans
    (mul_le_mul_of_nonneg_left ((b x hx).trans (le_abs_self R)) (norm_nonneg _))))

theorem row_coeff_order {P : ℂ → ℂ[X]} (deg : ∀ z, (P z).natDegree ≤ d)
    (hf : FiniteType f) (hg : FiniteType g) (an : AnalyticOnNhd ℂ g univ) (nz : g 0 ≠ 0)
    (i w : V) (row : ∀ s z : ℂ, f (s • i + z • w) = g (s • i + z • w) * (P z).eval s)
    (k : ℕ) : OrderQuotient (fun z => (P z).coeff k) := by
  let S := {s : ℂ | g (s • i) ≠ 0}
  have cg : Continuous (fun s : ℂ => g (s • i)) := an.continuous.comp (by fun_prop)
  have zero (u : V) : (0 : ℂ) • u = 0 := by ext1 x; exact zero_mul _
  have inf : S.Infinite := infinite_of_mem_nhds 0
    (cg.continuousAt.eventually_ne (show g ((0:ℂ) • i) ≠ 0 by rw [zero]; exact nz))
  apply OrderQuotient.coeff deg inf
  intro s hs
  have dg : Differentiable ℂ g := fun x => (an x (mem_univ _)).differentiableAt
  refine ⟨fun z : ℂ => g (s • i + z • w),by fun_prop,by simpa only [zero,add_zero] using (show g (s • i) ≠ 0 from hs),
    hg.line_order (s • i) w,?_⟩
  simp_rw [mul_comm ((P _).eval s),← row]
  exact hf.line_order (s • i) w

/-- Rigidity of every zero-free coefficient in the first contact identity.
This applies in particular to the true leading coefficient whenever
the transverse degree theorem applies. -/
theorem Factorization.row_exponential (fact : Factorization K L f g) (hK : Body K)
    (real : ∃ y, j = axis y) (nz : lineJet (recentered g q) l j 0 ≠ 0)
    (lim : ∀ v, Tendsto (fun t => shiftedTilt K j t v) atTop (𝓝 (Z v)))
    {P : ℂ → ℂ[X]} (deg : ∀ z, (P z).natDegree ≤ d)
    (coef : ∀ k, Differentiable ℂ (fun z => (P z).coeff k))
    (i w : V) (row : ∀ s z : ℂ, let v := s • i + z • w
      Z v * Complex.exp (-(v (p+q))) = reversedJet (recentered g q) j l 0 v * (P z).eval s)
    {k : ℕ} (live : ∀ z, (P z).coeff k ≠ 0) :
    ∃ c : ℂ, ∀ z, (P z).coeff k = (P 0).coeff k * Complex.exp (c*z) := by
  have top := analytic_recentered fact.analyticB q
  have hg := (fact.typeB.recenter q).jet top l j
  have hf := (finiteType_of_tilt hK real lim).recenter (p+q)
  let a := (l.factorial:ℂ)⁻¹
  have sc : FiniteType (fun v => a * lineJet (recentered g q) l j v) := by
    obtain ⟨A,R,ha,hr,b⟩ := hg
    refine ⟨‖a‖ * A,R,mul_nonneg (norm_nonneg _) ha,hr,fun v => ?_⟩
    rw [norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (b _) (norm_nonneg _)
  have ac : AnalyticOnNhd ℂ (fun v => a * lineJet (recentered g q) l j v) univ :=
    fun v hv => analyticAt_const.mul (analytic_lineJet top l j v hv)
  have ne : a * lineJet (recentered g q) l j 0 ≠ 0 :=
    mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) nz
  refine (row_coeff_order deg hf sc ac ne i w ?_ k).exponential (coef k) live
  intro s z
  have e := row s z
  dsimp only at e
  rw [reversedJet_zero] at e
  exact e

end Matheron.Liu
