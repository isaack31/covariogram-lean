import LiuFactorization

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate BigOperators
noncomputable section
namespace Matheron.Liu

open Complex
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "Z" => Fin n → ℂ

/-- The frequency convention of Liu et al. has no factor of 2π. -/
def frequency (n : ℕ) : (Fin n → ℂ) →L[ℂ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ) :=
  (-I) • ∑ i : Fin n,
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).smulRight
      (ofRealCLM.comp (EuclideanSpace.proj i))

theorem frequency_apply (z : Z) (x : E) :
    frequency n z x = -I * ∑ i, z i * (x i : ℂ) := by
  simp [frequency]

theorem frequency_conj (z : Z) :
    frequency n (fun i => -conj (z i)) = bar (frequency n z) := by
  ext1 x
  simp [bar_apply, frequency_apply, Finset.sum_neg_distrib]

def indicatorTransform (K : Set E) (z : Z) : ℂ :=
  ∫ x in K, exp (-I * ∑ i, z i * (x i : ℂ))

theorem indicatorTransform_eq (K : Set E) (z : Z) :
    indicatorTransform K z = exponentialTransform K (frequency n z) := by
  simp only [indicatorTransform,exponentialTransform,frequency_apply]

structure HermitianEntire (f : (Fin n → ℂ) → ℂ) : Prop where
  entire : AnalyticOnNhd ℂ f univ
  hermitian : ∀ z, f (fun i => -conj (z i)) = conj (f z)
  growth : ∃ M R : ℝ, 0 ≤ M ∧ 0 ≤ R ∧ ∀ z, ‖f z‖ ≤ M * Real.exp (R * ‖z‖)

theorem to_frequency {F : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ) → ℂ}
    (a : AnalyticOnNhd ℂ F univ) (t : FiniteType F)
    (h : ∀ v, F (bar v) = conj (F v)) : HermitianEntire (F ∘ frequency n) := by
  refine ⟨fun z _ => (a _ (mem_univ _)).comp ((frequency n).analyticAt z), ?_, ?_⟩
  · intro z
    simp only [Function.comp_apply,frequency_conj,h]
  · obtain ⟨M,R,pm,pr,b⟩ := t
    refine ⟨M,R * ‖frequency n‖,pm,by positivity,fun z => (b _).trans ?_⟩
    rw [mul_assoc R]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ((frequency n).le_opNorm z) pr)) pm

/-- Lemma 3.1(i) in complex coordinates, with the integral, reflection,
Hermitian symmetry and normalization stated in the paper's convention. -/
theorem fourier_factorization {K L : Set (EuclideanSpace ℝ (Fin n))} (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) :
    ∃ α β : (Fin n → ℂ) → ℂ, HermitianEntire α ∧ HermitianEntire β ∧ α 0 = 1 ∧
      ∀ z, indicatorTransform K z = α z * β z ∧ indicatorTransform L z = α z * β (-z) := by
  obtain ⟨A,B,h⟩ := factorization hK hL eq
  refine ⟨A ∘ frequency n, B ∘ frequency n, to_frequency h.analyticA h.typeA h.hermitianA,
    to_frequency h.analyticB h.typeB h.hermitianB, by simp [h.unit], fun z => ?_⟩
  rw [indicatorTransform_eq,indicatorTransform_eq,h.left,h.right]
  simp only [Function.comp_apply,map_neg,and_self]

end Matheron.Liu
