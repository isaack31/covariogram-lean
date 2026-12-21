import ChordTrace
import ContactFields
import FullChords

/-! The full (unextracted) Laplace moment controls each bounded window
in a sheared chart. The horizontal displacement is immaterial. -/
open Set MeasureTheory Filter Matheron.Boundary
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
open Tangential
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {D : Set X} {n : X} {δ C M L l h : ℝ} {q : X → ℝ}

theorem SideChart.frame (S : SideChart D n δ C) :
    ∃ A : ChordFrame n, A.basis = S.chart.e := by
  let e := S.chart.e
  have p : MeasurePreserving e.repr.toMeasurableEquiv := e.repr.measurePreserving
  have mp := (p.trans (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin 2))).trans (volume_preserving_finTwoArrow ℝ)
  refine ⟨⟨e,_,S.normal,mp,?_⟩,rfl⟩
  intro y
  change ((e.repr y) 0,(e.repr y) 1) = _
  rw [e.repr_apply_apply,e.repr_apply_apply,show e 1 = n from S.normal]

namespace ChordFrame
variable (A : ChordFrame n)

private theorem row_window (hd : Body D) (mq : Measurable q)
    (bd : ∀ y ∈ D, ‖q y‖ ≤ L) (nn : ∀ y, 0 ≤ q y) (pl : 0 < l) (pm : 0 < M)
    (r c : ℝ) :
    (∫ x in Icc (-M) M, D.indicator q (A.point D r (l*x+c))) ≤ A.column D q r/l := by
  let f (t : ℝ) := D.indicator q (A.point D r t)
  have meas : Measurable (A.point D r) :=
    A.coord.symm.measurable.comp (measurable_id.prodMk measurable_const)
  have ms : MeasurableSet (A.strip D r) := hd.compact.measurableSet.preimage meas
  have eq : f = (A.strip D r).indicator (q ∘ A.point D r) := by
    ext t
    by_cases ht : A.point D r t ∈ D <;> simp [f,strip,ht]
  have int : Integrable f volume := by
    rw [eq,integrable_indicator_iff ms]
    refine (integrableOn_const (C := L) (A.strip_finite hd r).ne).mono'
      (mq.comp meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem ms] with t ht using bd _ ht
  have same : A.column D q r = ∫ t, f t := by rw [eq,integral_indicator ms]; rfl
  change (∫ x in Icc (-M) M, f (l*x+c)) ≤ _
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : -M ≤ M),
    intervalIntegral.integral_comp_mul_add f pl.ne',smul_eq_mul,
    intervalIntegral.integral_of_le (by nlinarith : l*(-M)+c ≤ l*M+c),same,div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr pl.le)
  exact setIntegral_le_integral int (Eventually.of_forall fun t => indicator_nonneg
    (fun x _ => nn x) _)

theorem window_bound (S : SideChart D n δ C) (same : A.basis = S.chart.e)
    (hd : Body D) (mq : Measurable q) (bd : ∀ y ∈ D, ‖q y‖ ≤ L)
    (nn : ∀ y, 0 ≤ q y) (pl : 0 < l) (pm : 0 < M)
    (ii : IntegrableOn (fun u => Real.exp (-u)*(A.column D q (h*u)/l)) (Ioi 0)) :
    (∫ z in box M, D.indicator q (S.chart.fromEnd l h z)) ≤
      Real.exp M * ∫ u in Ioi (0:ℝ), ‖Real.exp (-u)*(A.column D q (h*u)/l)‖ := by
  let f (z : Base) := D.indicator q (S.chart.fromEnd l h z)
  have int : IntegrableOn f (box M) := by
    refine (integrableOn_const (C := |L|) (compact_box M).measure_lt_top.ne).mono'
      ((mq.indicator hd.compact.measurableSet).comp
        (S.chart.continuous_fromEnd l h).measurable).aestronglyMeasurable ?_
    filter_upwards with z
    unfold f
    by_cases hz : S.chart.fromEnd l h z ∈ D
    · rw [indicator_of_mem hz]
      exact (bd _ hz).trans (le_abs_self _)
    rw [indicator_of_notMem hz,norm_zero]
    exact abs_nonneg _
  let c (u : ℝ) := ⟪S.chart.e 0,S.chart.p⟫ - S.chart.q * (h*u)
  have line (u x : ℝ) : S.chart.fromEnd l h (x,u) = A.point D (h*u) (l*x+c u) := by
    apply A.coord.injective
    rw [point,A.coord.apply_symm_apply,A.eq,same]
    apply Prod.ext
    · simp [c,ArcChart.fromEnd,ArcChart.pointAt,inner_sub_right,inner_add_right,
        real_inner_smul_right,S.chart.e.inner_eq_ite]
      ring
    have e := (congrArg Prod.snd (S.chart.coords_fromEnd l h (x,u)))
    change S.chart.depth _ = h*u at e
    rw [S.depth] at e
    change ⟪n, S.chart.fromEnd l h (x,u)⟫ = _
    linarith only [e]
  change (∫ z in box M, f z) ≤ _
  unfold IntegrableOn at int
  rw [box,Measure.volume_eq_prod,← Measure.prod_restrict] at int ⊢
  rw [integral_prod_symm _ int]
  have cut : Ioc (0:ℝ) M ⊆ Ioi 0 := fun _ h => h.1
  have small := int.integral_prod_right
  change IntegrableOn _ (Icc 0 M) at small
  rw [integral_Icc_eq_integral_Ioc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set ii.norm (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun _ h => cut h)) (Real.exp_pos M).le)
  rw [← integral_const_mul]
  refine setIntegral_mono_on (small.mono_set Ioc_subset_Icc_self)
    (((ii.mono_set cut).norm).const_mul _) measurableSet_Ioc ?_
  intro u hu
  simp only [f,line]
  refine (A.row_window hd mq bd nn pl pm (h*u) (c u)).trans ?_
  have nonneg : 0 ≤ A.column D q (h*u)/l :=
    div_nonneg (integral_nonneg (fun _ => nn _)) pl.le
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le nonneg),← mul_assoc,← Real.exp_add]
  exact le_mul_of_one_le_left nonneg (Real.one_le_exp_iff.mpr (by linarith [hu.2]))

end ChordFrame
end Matheron.Contact
