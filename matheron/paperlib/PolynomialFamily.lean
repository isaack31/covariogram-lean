import LocalModels
import TauCeti.Analysis.Polynomial.GCD
import TauCeti.Analysis.Contour.Argument.PowerSum
import Mathlib.Analysis.Polynomial.MahlerMeasure
import TauCeti.Analysis.Polynomial.Division

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate BigOperators
noncomputable section
namespace Matheron.Liu

open Polynomial
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {x : W} {P Q : W → ℂ[X]} {m n j : ℕ}

/-- Local holomorphic family of monic polynomials of fixed degree. -/
structure PolyAt (P : W → ℂ[X]) (x : W) (m : ℕ) : Prop where
  fixed : ∀ᶠ y in 𝓝 x, (P y).Monic ∧ (P y).natDegree = m
  coeff : ∀ i, AnalyticAt ℂ (fun y => (P y).coeff i) x

theorem polyAt_of_coeff (fix : ∀ᶠ y in 𝓝 x, (P y).Monic ∧ (P y).natDegree = m)
    (an : ∀ i < m, AnalyticAt ℂ (fun y => (P y).coeff i) x) : PolyAt P x m := by
  refine ⟨fix, fun k => ?_⟩
  rcases lt_trichotomy k m with l|rfl|r
  · exact an _ l
  · apply (analyticAt_const (v := (1:ℂ))).congr
    filter_upwards [fix] with y hy
    exact (by rw [← hy.2, coeff_natDegree, hy.1.leadingCoeff] : (1:ℂ) = (P y).coeff k)
  · apply (analyticAt_const (v := (0:ℂ))).congr
    filter_upwards [fix] with y hy
    exact (coeff_eq_zero_of_natDegree_lt (hy.2.trans_lt r)).symm

theorem PolyAt.near (h : PolyAt P x m) : ∀ᶠ y in 𝓝 x, PolyAt P y m := by
  have a : ∀ᶠ y in 𝓝 x, ∀ i : Fin m, AnalyticAt ℂ (fun v => (P v).coeff i) y :=
    eventually_all.mpr fun i => (h.coeff i).eventually_analyticAt
  filter_upwards [a,eventually_eventually_nhds.mpr h.fixed] with y hy fy
  exact polyAt_of_coeff fy (fun i hi => hy ⟨i,hi⟩)

theorem PolyAt.minor (h : PolyAt P x m) (q : PolyAt Q x n) (j k : ℕ) :
    AnalyticAt ℂ (fun y => subresultantCoeff (P y) (Q y) m n j k) x := by
  simp only [subresultantCoeff_def, Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply AnalyticAt.fun_mul analyticAt_const
  apply Finset.analyticAt_fun_prod
  intro l _
  induction l using Fin.addCases with
  | left l =>
    simp only [subresultantCoeffMatrix_castAdd]
    split_ifs <;> first | exact q.coeff _ | exact analyticAt_const
  | right l =>
    simp only [subresultantCoeffMatrix_natAdd]
    split_ifs <;> first | exact h.coeff _ | exact analyticAt_const

theorem PolyAt.psc (h : PolyAt P x m) (q : PolyAt Q x n) (j : ℕ) :
    AnalyticAt ℂ (fun y => Polynomial.psc (P y) (Q y) m n j) x := by
  simpa only [subresultantCoeff_self] using h.minor q j j

theorem PolyAt.generic_degree (h : PolyAt P x m) (q : PolyAt Q x n) :
    ∃ j ≤ min m n, (∃ᶠ y in 𝓝 x, (P y).psc (Q y) m n j ≠ 0) ∧
      ∀ᶠ y in 𝓝 x, (P y).psc (Q y) m n j ≠ 0 →
        (EuclideanDomain.gcd (P y) (Q y)).natDegree = j := by
  classical
  let A (j : ℕ) := ∃ᶠ y in 𝓝 x, (P y).psc (Q y) m n j ≠ 0
  have endp : A (min m n) := by
    refine Eventually.frequently ?_
    filter_upwards [h.fixed,q.fixed] with y hy qy
    have e : (P y).coeff m = 1 := by rw [← hy.2, coeff_natDegree, hy.1.leadingCoeff]
    have f : (Q y).coeff n = 1 := by rw [← qy.2, coeff_natDegree, qy.1.leadingCoeff]
    simp [psc_min, e, f]
  have ex : ∃ j, A j := ⟨_,endp⟩
  let j := Nat.find ex
  have low : ∀ᶠ y in 𝓝 x, ∀ i : Fin j, (P y).psc (Q y) m n i = 0 := by
    refine eventually_all.mpr fun i => ?_
    have e : ¬ A i := Nat.find_min ex i.isLt
    simpa [A, not_frequently] using e
  refine ⟨j,Nat.find_min' ex endp,Nat.find_spec ex, ?_⟩
  filter_upwards [low,h.fixed,q.fixed] with y ly hy qy ey
  rw [natDegree_gcd_eq_iff_psc, hy.2, qy.2]
  exact ⟨ey,fun i hi => ly ⟨i,hi⟩⟩

end Matheron.Liu
