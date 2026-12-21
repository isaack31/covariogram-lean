import SupportPlane
import SupportContact
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp

/-! The cosine integral of a truncated roof in terms of its support points. -/
open Set MeasureTheory Filter Real
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Profile

variable {K : Set (ℝ × ℝ)} {R N r : ℝ}

theorem Width.int_deficit (k : Width K R) (N : ℝ) :
    IntegrableOn (fun t => deficit R t (absc K t)) (Icc (-N) N) := by
  have m : Measurable (fun t => deficit R t (absc K t)) :=
    Measurable.ite (measurableSet_le measurable_const measurable_id)
      (measurable_const.sub k.mono.measurable) (measurable_const.add k.mono.measurable)
  refine (integrable_const (μ := volume.restrict (Icc (-N) N)) (2*R)).mono'
    m.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have h := abs_le.mp (k.bound t)
  rw [Real.norm_eq_abs]
  unfold deficit
  split <;> exact abs_le.mpr ⟨by linarith [k.nn,h.1,h.2],by linarith [h.1,h.2]⟩

theorem Width.int_cos_diff (k : Width K R) (r N : ℝ) :
    IntegrableOn (fun t => cos (r * absc K t) - cos (r*R)) (Icc (-N) N) := by
  have m : Measurable (fun t => cos (r * absc K t) - cos (r*R)) :=
    (continuous_cos.measurable.comp (measurable_const.mul k.mono.measurable)).sub measurable_const
  refine (integrable_const (μ := volume.restrict (Icc (-N) N)) (2 : ℝ)).mono'
    m.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]
  exact (abs_sub _ _).trans ((add_le_add (abs_cos_le_one _) (abs_cos_le_one _)).trans_eq
    (by norm_num))

theorem Width.integral_deficit (k : Width K R) (pn : 0 ≤ N) :
    (∫ t in Icc (-N) N, deficit R t (absc K t)) = 2 * supAt K 0 - face K R N := by
  have l : -N ≤ 0 := neg_nonpos.mpr pn
  have ia (a b : ℝ) : IntegrableOn (absc K) (Icc a b) :=
    MonotoneOn.integrableOn_isCompact isCompact_Icc (k.mono.monotoneOn _)
  have ic (a b : ℝ) : IntegrableOn (fun _ => R) (Icc a b) := integrable_const _
  have left : (∫ t in Ico (-N) 0, deficit R t (absc K t)) =
      ∫ t in Ico (-N) 0, R + absc K t :=
    setIntegral_congr_fun measurableSet_Ico fun t ht => ite_eq_right (not_le.mpr ht.2)
  have right : (∫ t in Icc 0 N, deficit R t (absc K t)) =
      ∫ t in Icc 0 N, R - absc K t :=
    setIntegral_congr_fun measurableSet_Icc fun t ht => ite_eq_left ht.1
  have ds : Disjoint (Ico (-N) 0) (Icc 0 N) :=
    disjoint_left.mpr fun _ a b => (not_le.mpr a.2) b.1
  have subl : Ico (-N) 0 ⊆ Icc (-N) N :=
    fun _ h => ⟨h.1,h.2.le.trans pn⟩
  have subr : Icc 0 N ⊆ Icc (-N) N :=
    fun _ h => ⟨l.trans h.1,h.2⟩
  rw [← Ico_union_Icc_eq_Icc l pn,setIntegral_union ds measurableSet_Icc
    ((k.int_deficit N).mono_set subl) ((k.int_deficit N).mono_set subr),left,right,
    ← integral_Icc_eq_integral_Ico,integral_add (ic _ _) (ia _ _),
    integral_sub (ic _ _) (ia _ _),k.primitive l,k.primitive pn,
    setIntegral_const,setIntegral_const,Real.volume_real_Icc_of_le l,
    Real.volume_real_Icc_of_le pn,smul_eq_mul,smul_eq_mul,face]
  ring

private theorem cos_primitive (pr : 0 < r) (s : ℝ) :
    HasDerivAt (fun x => sin (r*x)/r) (cos (r*s)) s := by
  simpa only [mul_div_cancel_right₀ _ pr.ne'] using
    ((hasDerivAt_const_mul (x := s) r).sin.div_const r)

private theorem cos_integral (pr : 0 < r) (pR : 0 ≤ R) :
    (∫ s in Icc (-R) R, cos (r*s)) = 2 * sin (r*R) / r := by
  have c : Continuous (fun s => cos (r*s)) := by fun_prop
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (neg_le_self pR),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => cos_primitive pr s)
      (c.intervalIntegrable _ _),mul_neg,sin_neg]
  ring

theorem symmetric_integral (pR : 0 ≤ R) (f : ℝ → ℝ) :
    (∫ s in Icc (-R) R, f (-s)) = ∫ s in Icc (-R) R, f s := by
  simp only [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (neg_le_self pR)]
  rw [intervalIntegral.integral_comp_neg,neg_neg]

private theorem positive_hinge (pr : 0 < r) {x : ℝ} (hx : x ∈ Icc (-R) R) :
    r^2 * (∫ s in Icc (-R) R, cos (r*s) * max 0 (s-x)) =
      r * sin (r*R) * (R-x) - (cos (r*x) - cos (r*R)) := by
  let f (s : ℝ) := cos (r*s) * max 0 (s-x)
  have c : Continuous f := by unfold f; fun_prop
  have l : ∀ s ∈ uIcc (-R) x, HasDerivAt (fun _ => (0 : ℝ)) (f s) s := by
    rw [uIcc_of_le hx.1]
    intro s hs
    unfold f
    rw [max_eq_left (sub_nonpos.mpr hs.2),mul_zero]
    exact hasDerivAt_const _ _
  have h : ∀ s ∈ uIcc x R,
      HasDerivAt (fun z => sin (r*z)/r * (z-x) + cos (r*z)/r^2) (f s) s := by
    rw [uIcc_of_le hx.2]
    intro s hs
    unfold f
    rw [max_eq_right (sub_nonneg.mpr hs.1)]
    convert ((cos_primitive pr s).mul ((hasDerivAt_id' s).sub_const x)).add
      ((hasDerivAt_const_mul (x := s) r).cos.div_const (r^2)) using 1
    field_simp
    ring
  have i : IntervalIntegrable f volume (-R) x := c.intervalIntegrable _ _
  have j : IntervalIntegrable f volume x R := c.intervalIntegrable _ _
  change r^2 * (∫ s in Icc (-R) R, f s) = _
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (hx.1.trans hx.2),
    ← intervalIntegral.integral_add_adjacent_intervals i j,
    intervalIntegral.integral_eq_sub_of_hasDerivAt l i,
    intervalIntegral.integral_eq_sub_of_hasDerivAt h j]
  field_simp
  ring

private theorem hinge_integral (pr : 0 < r) (pR : 0 ≤ R) (t : ℝ)
    {x : ℝ} (hx : |x| ≤ R) :
    r^2 * (∫ s in Icc (-R) R, cos (r*s) * hinge s t x) =
      r * sin (r*R) * deficit R t x - (cos (r*x) - cos (r*R)) := by
  by_cases h : 0 ≤ t
  · simpa only [hinge,deficit,ite_eq_left h] using positive_hinge pr (abs_le.mp hx)
  have nx : -x ∈ Icc (-R) R := abs_le.mp (by simpa only [abs_neg] using hx)
  have e := positive_hinge pr nx
  rw [← symmetric_integral pR (fun s => cos (r*s) * max 0 (s- -x))] at e
  simpa only [hinge,deficit,ite_eq_right h,mul_neg,cos_neg,neg_sub_neg,sub_neg_eq_add,neg_add_eq_sub] using e

private theorem Width.measurable_hinge (k : Width K R) :
    Measurable (fun p : ℝ × ℝ => hinge p.1 p.2 (absc K p.2)) :=
  Measurable.ite (measurableSet_le measurable_const measurable_snd)
    (measurable_const.max (measurable_fst.sub (k.mono.measurable.comp measurable_snd)))
    (measurable_const.max ((k.mono.measurable.comp measurable_snd).sub measurable_fst))

theorem Width.measurable_trunc (k : Width K R) (N : ℝ) : Measurable (trunc K N) := by
  unfold trunc
  exact measurable_const.sub
    (k.measurable_hinge.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Icc (-N) N))).measurable

private theorem Width.swap_hinge (k : Width K R) (r N : ℝ) :
    IntegrableOn (fun s => cos (r*s) * (∫ t in Icc (-N) N, hinge s t (absc K t)))
      (Icc (-R) R) ∧
    (∫ s in Icc (-R) R, cos (r*s) * (∫ t in Icc (-N) N, hinge s t (absc K t))) =
      ∫ t in Icc (-N) N, ∫ s in Icc (-R) R, cos (r*s) * hinge s t (absc K t) := by
  let μ := volume.restrict (Icc (-R) R)
  let ν := volume.restrict (Icc (-N) N)
  have ae : ∀ᵐ p : ℝ × ℝ ∂μ.prod ν, p.1 ∈ Icc (-R) R :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have m : Measurable (fun p : ℝ × ℝ => cos (r*p.1) * hinge p.1 p.2 (absc K p.2)) :=
    (continuous_cos.measurable.comp (measurable_const.mul measurable_fst)).mul k.measurable_hinge
  have i : Integrable (Function.uncurry (fun s t => cos (r*s) * hinge s t (absc K t)))
      (μ.prod ν) := by
    refine (integrable_const (μ := μ.prod ν) (2*R)).mono' m.aestronglyMeasurable ?_
    filter_upwards [ae] with p hp
    change ‖cos (r*p.1) * hinge p.1 p.2 (absc K p.2)‖ ≤ 2*R
    rw [Real.norm_eq_abs,abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans ?_
    have b := abs_le.mp (k.bound p.2)
    unfold hinge
    split <;> rw [abs_of_nonneg (le_max_left _ _)] <;>
      exact max_le (by linarith [k.nn]) (by linarith [hp.1,hp.2,b.1,b.2])
  simp_rw [← integral_const_mul]
  exact ⟨i.integral_prod_left,integral_integral_swap i⟩

theorem Width.oscillation_eq (k : Width K R) (pr : 0 < r) (pn : 0 ≤ N) :
    oscillation K R r N = r^2 * ∫ s in Icc (-R) R, cos (r*s) * trunc K N s := by
  obtain ⟨i,sw⟩ := k.swap_hinge r N
  have j : IntegrableOn (fun s => cos (r*s)) (Icc (-R) R) :=
    (show Continuous (fun s => cos (r*s)) by fun_prop).integrableOn_Icc
  have h : r^2 * (∫ s in Icc (-R) R,
      cos (r*s) * (∫ t in Icc (-N) N, hinge s t (absc K t))) =
      r * sin (r*R) * (2 * supAt K 0 - face K R N) -
        (∫ t in Icc (-N) N, cos (r * absc K t) - cos (r*R)) := by
    rw [sw,← integral_const_mul]
    refine (setIntegral_congr_fun measurableSet_Icc (g := fun t =>
      r * sin (r*R) * deficit R t (absc K t) - (cos (r * absc K t) - cos (r*R)))
      (fun t _ => hinge_integral pr k.nn t (k.bound t))).trans ?_
    rw [integral_sub ((k.int_deficit N).const_mul _) (k.int_cos_diff r N),
      integral_const_mul,k.integral_deficit pn]
  simp only [trunc,mul_sub (cos (r*_)) (supAt K 0)]
  rw [integral_sub (j.mul_const _) i,mul_sub,h,integral_mul_const,
    cos_integral pr k.nn,oscillation]
  field_simp
  ring

end Matheron.Profile
