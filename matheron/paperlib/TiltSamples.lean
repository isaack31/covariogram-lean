import ChartLeading
import FiniteGrid

/-! Compactness at d+1 test slopes for a family of degree d. A single
ultrafilter works for every row and column, including uncountable grids. -/
open Filter Set Polynomial
open scoped Topology
noncomputable section
namespace Matheron.Contact

def SampleBound (d : ℕ) (R : ℕ → ℝ → ℝ) :=
  ∃ s : Finset ℝ, s.card = d+1 ∧ ∀ t ∈ s, ∃ M : ℝ, ∀ᶠ n in atTop, |R n t| ≤ M

/-- Limits at a unisolvent set of nodes control evaluation even when
the argument moves with the index. -/
theorem interpolate_limit {d : ℕ} {R : ℕ → ℝ → ℝ} {s : Finset ℝ} (card : s.card = d+1)
    (poly : ∀ n, ∃ P : ℝ[X], P.natDegree ≤ d ∧ ∀ t, R n t = P.eval t)
    {U : Filter ℕ} (converge : ∀ t ∈ s, ∃ a : ℝ, Tendsto (fun n => R n t) U (𝓝 a)) :
    ∃ P : ℝ[X], P.natDegree ≤ d ∧ ∀ {t : ℝ} {u : ℕ → ℝ}, Tendsto u U (𝓝 t) →
      Tendsto (fun n => R n (u n)) U (𝓝 (P.eval t)) := by
  choose! a ha using converge
  have inj : InjOn (id : ℝ → ℝ) (s : Set ℝ) := fun _ _ _ _ h => h
  let Q := Lagrange.interpolate s id a
  refine ⟨Q,?_,?_⟩
  · by_cases zero : Q = 0
    · simp [zero]
    have lt : Q.degree < ↑s.card := Lagrange.degree_interpolate_lt a inj
    rw [← natDegree_lt_iff_degree_lt zero,card] at lt
    omega
  · intro t u hu
    have ct (P : ℝ[X]) : Continuous (fun x => P.eval x) := by
      simp_rw [eval_eq_sum_range' (Nat.lt_succ_self P.natDegree)]
      fun_prop
    have eq (n) : R n (u n) = ∑ j ∈ s, R n j * (Lagrange.basis s id j).eval (u n) := by
      obtain ⟨P,hP,e⟩ := poly n
      have small : P.degree < ↑s.card := by
        apply degree_le_natDegree.trans_lt
        rw [card]
        exact_mod_cast Nat.lt_succ_of_le hP
      have h := congrArg (eval (u n)) (Lagrange.eq_interpolate inj small)
      simpa only [e,Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,id] using h
    unfold Q
    rw [Lagrange.interpolate_apply,eval_finsetSum]
    simp only [eval_mul,eval_C]
    exact (tendsto_finsetSum s fun j hj =>
      (ha j hj).mul (((ct (Lagrange.basis s id j)).tendsto t).comp hu)).congr'
      (Eventually.of_forall fun n => (eq n).symm)

theorem sample_moving {d : ℕ} {R : ℕ → ℝ → ℝ} (bd : SampleBound d R)
    (poly : ∀ n, ∃ P : ℝ[X], P.natDegree ≤ d ∧ ∀ t, R n t = P.eval t)
    (U : Ultrafilter ℕ) (top : (U : Filter ℕ) ≤ atTop) :
    ∃ P : ℝ[X], P.natDegree ≤ d ∧ ∀ {t : ℝ} {u : ℕ → ℝ}, Tendsto u U (𝓝 t) →
      Tendsto (fun n => R n (u n)) U (𝓝 (P.eval t)) := by
  obtain ⟨s,card,b⟩ := bd
  have converge (t : ℝ) (ht : t ∈ s) :
      ∃ a : ℝ, Tendsto (fun n => R n t) U (𝓝 a) := by
    obtain ⟨M,hm⟩ := b t ht
    have mem : Icc (-M) M ∈ U.map (fun n => R n t) :=
      (hm.filter_mono top).mono (fun n h => abs_le.mp h)
    obtain ⟨a,_,ha⟩ := isCompact_Icc.ultrafilter_le_nhds' _ mem
    exact ⟨a,ha⟩
  exact interpolate_limit card poly converge

theorem sample_limit {d : ℕ} {R : ℕ → ℝ → ℝ} (bd : SampleBound d R)
    (poly : ∀ n, ∃ P : ℝ[X], P.natDegree ≤ d ∧ ∀ t, R n t = P.eval t)
    (U : Ultrafilter ℕ) (top : (U : Filter ℕ) ≤ atTop) :
    ∃ P : ℝ[X], P.natDegree ≤ d ∧ ∀ t,
      Tendsto (fun n => R n t) U (𝓝 (P.eval t)) := by
  obtain ⟨P,h,l⟩ := sample_moving bd poly U top
  exact ⟨P,h,fun _ => l tendsto_const_nhds⟩

end Matheron.Contact

namespace Matheron.Liu

local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E₆ →L[ℝ] ℂ)

theorem Along.real_sample {f : V → ℂ} {i : V} {d : ℕ} (al : Along f i d) (z : V) (b : ℝ) :
    ∃ P : ℝ[X], P.natDegree ≤ d ∧ ∀ t : ℝ,
      b * (f (z + (t : ℂ) • i)).re = P.eval t := by
  let c (k : ℕ) := (k.factorial : ℂ)⁻¹ * lineJet f k i z
  refine ⟨∑ k ∈ Finset.range (d+1), C (b * (c k).re) * X^k,?_,fun t => ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro k hk
    exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le k).trans
      (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
  · rw [al,Complex.re_sum,Finset.mul_sum,eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change b * (c k * (t:ℂ)^k).re = _
    rw [eval_C_mul,eval_pow,eval_X,← Complex.ofReal_pow,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_assoc]

end Matheron.Liu
