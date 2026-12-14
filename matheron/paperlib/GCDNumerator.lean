import PolynomialFamily

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate BigOperators
noncomputable section
namespace Matheron.Liu

open Polynomial
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {x : W} {P Q : W → ℂ[X]} {m n j : ℕ}

def monicGCD (p q : ℂ[X]) := normalize (EuclideanDomain.gcd p q)

theorem monicGCD_dvd (p q : ℂ[X]) : monicGCD p q ∣ p :=
  normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left p q)

theorem monicGCD_monic {p : ℂ[X]} (hp : p.Monic) (q : ℂ[X]) : (monicGCD p q).Monic := by
  apply monic_normalize
  intro e
  have d := EuclideanDomain.gcd_dvd_left p q
  rw [e, zero_dvd_iff] at d
  exact hp.ne_zero d

theorem PolyAt.numerator (h : PolyAt P x m) (q : PolyAt Q x n) (hj : j ≤ min m n)
    (i : ℕ) :
    ∃ f : W → ℂ, AnalyticAt ℂ f x ∧ ∀ᶠ y in 𝓝 x,
      (EuclideanDomain.gcd (P y) (Q y)).natDegree = j →
        f y = (P y).psc (Q y) m n j * (monicGCD (P y) (Q y)).coeff i := by
  by_cases lt : j < min m n
  · have a : AnalyticAt ℂ (fun y => ((P y).subresultant (Q y) m n j).coeff i) x := by
      simp only [coeff_subresultant]
      split_ifs
      · exact h.minor q _ _
      · exact analyticAt_const
    refine ⟨_,a,?_⟩
    filter_upwards [h.fixed,q.fixed] with y hy qy deg
    have e := subresultant_natDegree_gcd hy.2.le qy.2.le (deg.trans_lt lt)
    rw [deg] at e
    rw [e, coeff_C_mul]
    rfl
  rcases (show j = m ∨ j = n by omega) with e | e
  · refine ⟨_, (h.psc q j).fun_mul (h.coeff i), ?_⟩
    filter_upwards [h.fixed] with y hy deg
    have a := associated_of_dvd_of_natDegree_le (monicGCD_dvd (P y) (Q y)) hy.1.ne_zero
      (by rw [monicGCD, natDegree_normalize, deg, hy.2, e])
    rw [← (monicGCD_monic hy.1 (Q y)).normalize_eq_self,
      normalize_eq_normalize_iff_associated.mpr a, hy.1.normalize_eq_self]
  · refine ⟨_, (h.psc q j).fun_mul (q.coeff i), ?_⟩
    filter_upwards [h.fixed,q.fixed] with y hy qy deg
    have a := associated_of_dvd_of_natDegree_le
      (EuclideanDomain.gcd_dvd_right (P y) (Q y)) qy.1.ne_zero
      (by rw [deg, qy.2, e])
    rw [monicGCD, normalize_eq_normalize_iff_associated.mpr a, qy.1.normalize_eq_self]

theorem PolyAt.gcd_bound (h : PolyAt P x m) (Q : W → ℂ[X]) (i j : ℕ) :
    ∃ B : ℝ, ∀ᶠ y in 𝓝 x, (EuclideanDomain.gcd (P y) (Q y)).natDegree = j →
      ‖(monicGCD (P y) (Q y)).coeff i‖ ≤ B := by
  let S := fun y => ∑ t ∈ Finset.range (m+1), ‖(P y).coeff t‖
  have c : ContinuousAt S x :=
    tendsto_finsetSum _ fun t _ => (h.coeff t).continuousAt.norm.tendsto
  refine ⟨(j.choose i : ℝ) * (S x + 1), ?_⟩
  filter_upwards [h.fixed,c.eventually (gt_mem_nhds (show S x < S x + 1 by linarith))]
    with y hy sy deg
  obtain ⟨r,er⟩ := monicGCD_dvd (P y) (Q y)
  have mr := (monicGCD_monic hy.1 (Q y)).of_mul_monic_left (er ▸ hy.1)
  have one := one_le_mahlerMeasure_of_one_le_norm_leadingCoeff
    (p := r) (by rw [mr.leadingCoeff, norm_one])
  have b := norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i
    (monicGCD (P y) (Q y)) r one
  rw [← er, show (monicGCD (P y) (Q y)).natDegree = j by
    rw [monicGCD, natDegree_normalize, deg]] at b
  refine b.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (P y).mahlerMeasure_le_sum_norm_coeff.trans ?_
  rw [sum_over_range _ (fun _ => norm_zero), hy.2]
  exact sy.le

end Matheron.Liu
