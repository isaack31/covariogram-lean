import Gluing
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate
noncomputable section
namespace Matheron.Liu

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "V" => E →L[ℝ] ℂ
local notation "P" => FormalMultilinearSeries ℂ (E →L[ℝ] ℂ) ℂ

/-! It suffices to interpolate each Taylor coefficient on generic lines
by a homogeneous polynomial. No convergence of the interpolants and no
global analytic factor is assumed. The estimates are only on real forms. -/

def term (p : P) (n : ℕ) (v : V) := p n (fun _ => v)

def assemble (p : P) (v : V) := ∑' n, term p n v

def RealCoefficients (p : P) (R : ℝ) : Prop :=
  ∀ n : ℕ, ∀ u : V, bar u = u → ‖term p n u‖ ≤ (R * ‖u‖)^n / n.factorial

def Matches (p : P) (v : V) (f : ℂ → ℂ) : Prop :=
  ∀ n : ℕ, term p n v = (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0

variable {p q : FormalMultilinearSeries ℂ (E →L[ℝ] ℂ) ℂ} {R : ℝ}

theorem term_smul (p : P) (n : ℕ) (t : ℂ) (v : V) :
    term p n (t • v) = t^n * term p n v := by
  simpa only [term, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
    (p n).map_smul_univ (fun _ => t) (fun _ => v)

theorem term_analytic (p : P) (n : ℕ) : AnalyticOnNhd ℂ (term p n) univ := by
  let d : V →L[ℂ] (Fin n → V) := ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℂ _)
  intro x _
  exact ((p n).analyticOnNhd (s := univ) _ (mem_univ _)).comp (d.analyticAt x)

theorem Matches.line {f : ℂ → ℂ} {v : V} (h : Matches p v f)
    (ent : Differentiable ℂ f) (t : ℂ) : assemble (E := E) p (t • v) = f t := by
  have hh := Complex.hasSum_taylorSeries_of_entire ent 0 t
  unfold assemble
  refine (tsum_congr (fun n => ?_)).trans hh.tsum_eq
  rw [term_smul, h n, sub_zero, smul_eq_mul, smul_eq_mul]
  ring

/-- The factor 2 comes from the disk v + z² • bar v, independently of n. -/
theorem RealCoefficients.bound (h : RealCoefficients (E := E) p R) (pos : 0 ≤ R) (n : ℕ) (v : V) :
    ‖term p n v‖ ≤ (2 * R * ‖v‖)^n / n.factorial := by
  rw [mul_assoc, mul_left_comm (2:ℝ)]
  apply disk_bound_of_mono (b := fun r => (R * r)^n / n.factorial) (term_analytic p n)
  · intro x hx y _ le
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg pos hx) (mul_le_mul_of_nonneg_left le pos) n) (by positivity)
  · intro u hu t
    rw [term_smul, norm_mul, norm_pow, norm_smul]
    refine (mul_le_mul_of_nonneg_left (h n u hu) (by positivity)).trans_eq ?_
    rw [← mul_div_assoc, ← mul_pow, mul_left_comm ‖t‖]

variable [FiniteDimensional ℝ E] in
theorem RealCoefficients.entire (h : RealCoefficients (E := E) p R) (pos : 0 ≤ R) :
    AnalyticOnNhd ℂ (assemble (E := E) p) univ := by
  let : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  intro x _
  let b := ‖x‖ + 1
  let U := ball (0 : V) b
  have openU : IsOpen U := isOpen_ball
  have inside : x ∈ U := by simp [U, b]
  have bound (n : ℕ) (v : V) (hv : v ∈ U) :
      ‖term p n v‖ ≤ (2 * R * b)^n / n.factorial := by
    rw [show U = ball (0 : V) b from rfl, mem_ball, dist_zero_right] at hv
    exact (h.bound pos n v).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hv.le (by positivity)) n)
      (by positivity))
  have lim := tendstoUniformlyOn_tsum
    (NormedSpace.expSeries_div_hasSum_exp (2 * R * b)).summable bound
  have diff : DifferentiableOn ℂ (assemble (E := E) p) U := by
    refine lim.differentiableOn (Eventually.of_forall fun _ => ?_) openU
    exact DifferentiableOn.fun_sum fun n _ v _ =>
      (term_analytic p n v (mem_univ _)).differentiableAt.differentiableWithinAt
  exact diff.analyticOnNhd_of_finiteDimensional openU x inside

theorem RealCoefficients.realType (h : RealCoefficients (E := E) p R) : RealType (assemble (E := E) p) R := by
  intro u hu t
  have maj (n : ℕ) : ‖term p n (t • u)‖ ≤ (R * ‖t • u‖)^n / n.factorial := by
    rw [term_smul, norm_mul, norm_pow, norm_smul]
    refine (mul_le_mul_of_nonneg_left (h n u hu) (by positivity)).trans_eq ?_
    rw [← mul_div_assoc, ← mul_pow, mul_left_comm ‖t‖]
  have e := NormedSpace.expSeries_div_hasSum_exp (R * ‖t • u‖)
  have s := Summable.of_nonneg_of_le (fun n => norm_nonneg _) maj e.summable
  rw [Real.exp_eq_exp_ℝ, ← e.tsum_eq]
  exact (norm_tsum_le_tsum_norm s).trans (s.tsum_le_tsum maj e.summable)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}

/-- Only the jets at t = 0 on generic lines need to be matched. The
coefficient bound is required solely on the real subspace. -/
structure Interpolates (K L : Set E) (p q : P) : Prop where
  jets : ∃ S : Set V, Dense S ∧ (∀ v ∈ S, bar v ∈ S) ∧
    ∀ v ∈ S, Matches p v (first K L v) ∧ Matches q v (second K L v)
  estimate : ∃ R : ℝ, 0 ≤ R ∧ RealCoefficients (E := E) p R ∧ RealCoefficients (E := E) q R

theorem Interpolates.coherent (hK : Body K) (h : Interpolates K L p q) :
    Coherent K L (assemble (E := E) p) (assemble (E := E) q) := by
  obtain ⟨S, dense, stable, jets⟩ := h.jets
  obtain ⟨R, pos, a, b⟩ := h.estimate
  refine ⟨a.entire pos, b.entire pos, ⟨S,dense,stable,?_⟩, R,pos,a.realType,b.realType⟩
  intro v hv t
  obtain ⟨d,j⟩ := jets v hv
  exact ⟨d.line ((ray_valid hK v).common_sum _).entire t,
    j.line ((ray_valid hK v).rest_sum _).entire t⟩

theorem Interpolates.factorization (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (h : Interpolates K L p q) :
    Factorization K L (alpha K L (assemble (E := E) p)) (beta K L (assemble (E := E) q)) :=
  (h.coherent hK).factorization hK hL eq

end Matheron.Liu
