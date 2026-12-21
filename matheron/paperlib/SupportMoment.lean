import SupportHinge
import SupportPrimitive
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The two reflected roofs converge together to the vertical slice length. -/
open Set MeasureTheory Filter Real
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Profile

variable {K : Set (ℝ × ℝ)} {R : ℝ}

theorem Width.moment_eq (k : Width K R) (r : ℝ) :
    moment K r = ∫ s in Icc (-R) R,
      cos (r*s) * roof K s + cos (r*s) * roof (-K) (-s) := by
  let f (z : ℝ × ℝ) := cos (r*z.1)
  have c : Continuous f := by unfold f; fun_prop
  have i : Integrable (K.indicator f) ((volume : Measure ℝ).prod volume) :=
    (integrable_indicator_iff k.compact.measurableSet).mpr
      (c.continuousOn.integrableOn_compact k.compact)
  change (∫ z in K, f z) = _
  rw [Measure.volume_eq_prod,← integral_indicator k.compact.measurableSet,integral_prod _ i,
    ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs : s ∈ Icc (-R) R
  · have mem : roof K s ∈ {y : ℝ | (s,y) ∈ K} := k.roof_mem hs
    rw [k.slice hs] at mem
    have eq : (fun y => K.indicator f (s,y)) =
        (Icc (-roof (-K) (-s)) (roof K s)).indicator (fun _ => cos (r*s)) := by
      rw [← k.slice hs]
      funext y
      by_cases h : (s,y) ∈ K
      · rw [indicator_of_mem h,indicator_of_mem (show y ∈ {y : ℝ | (s,y) ∈ K} from h)]
      rw [indicator_of_notMem h,indicator_of_notMem (show y ∉ {y : ℝ | (s,y) ∈ K} from h)]
    rw [indicator_of_mem hs,eq,integral_indicator measurableSet_Icc,setIntegral_const,
      smul_eq_mul,Real.volume_real_Icc_of_le mem.1]
    ring
  rw [indicator_of_notMem hs]
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun y => ?_
  have out : (s,y) ∉ K := fun h => hs (k.image ▸ (show s ∈ Prod.fst '' K from ⟨_,h,rfl⟩))
  exact indicator_of_notMem out _

private theorem Width.trunc_norm (k : Width K R) (r N : ℝ)
    {s : ℝ} (hs : s ∈ Icc (-R) R) :
    ‖cos (r*s) * trunc K N s‖ ≤ |supAt K 0| + |supAt (-K) 0| := by
  have bot : -roof K s ≤ supAt (-K) 0 := by
    simpa using k.neg.le_sup 0 (neg_mem_neg.mpr (k.roof_mem hs))
  have top : trunc K N s ≤ supAt K 0 := by
    unfold trunc
    apply sub_le_self
    apply integral_nonneg
    intro t
    change 0 ≤ hinge s t (absc K t)
    unfold hinge
    split <;> exact le_max_left _ _
  rw [Real.norm_eq_abs,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans (abs_le.mpr ⟨?_,?_⟩)
  · linarith only [bot,k.trunc_ge hs N,abs_nonneg (supAt K 0),le_abs_self (supAt (-K) 0)]
  · linarith only [top,le_abs_self (supAt K 0),abs_nonneg (supAt (-K) 0)]

theorem Width.moment_limit (k : Width K R) {r : ℝ} (pr : 0 < r) :
    Tendsto (fun N => oscillation K R r N + oscillation (-K) R r N) atTop
      (𝓝 (r^2 * moment K r)) := by
  let μ := volume.restrict (Icc (-R) R)
  let B := |supAt K 0| + |supAt (-K) 0|
  let F (N s : ℝ) := cos (r*s) * trunc K N s
  let G (N s : ℝ) := cos (r*s) * trunc (-K) N (-s)
  have cm : Measurable (fun s => cos (r*s)) := by fun_prop
  have mf (N : ℝ) : Measurable (F N) := cm.mul (k.measurable_trunc N)
  have mg (N : ℝ) : Measurable (G N) :=
    cm.mul ((k.neg.measurable_trunc N).comp measurable_neg)
  have negmem {s : ℝ} (hs : s ∈ Icc (-R) R) : -s ∈ Icc (-R) R :=
    ⟨neg_le_neg hs.2,by linarith [hs.1]⟩
  have bf (N : ℝ) : ∀ᵐ s ∂μ, ‖F N s‖ ≤ B :=
    ae_restrict_of_forall_mem measurableSet_Icc fun _ hs => k.trunc_norm r N hs
  have bg (N : ℝ) : ∀ᵐ s ∂μ, ‖G N s‖ ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simpa only [G,B,mul_neg,cos_neg,neg_neg,add_comm] using k.neg.trunc_norm r N (negmem hs)
  have lim : Tendsto (fun N => ∫ s, F N s + G N s ∂μ) atTop (𝓝 (moment K r)) := by
    rw [k.moment_eq r]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B+B)
      (Eventually.of_forall fun N => ((mf N).add (mg N)).aestronglyMeasurable)
      (Eventually.of_forall fun N => ?_) (integrable_const _) ?_
    · filter_upwards [bf N,bg N] with s hs ht
      exact (norm_add_le _ _).trans (add_le_add hs ht)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact ((k.trunc_limit hs).const_mul (cos (r*s))).add
      ((k.neg.trunc_limit (negmem hs)).const_mul (cos (r*s)))
  refine (lim.const_mul (r^2)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with N pn
  have i : Integrable (F N) μ :=
    (integrable_const B).mono' (mf N).aestronglyMeasurable (bf N)
  have j : Integrable (G N) μ :=
    (integrable_const B).mono' (mg N).aestronglyMeasurable (bg N)
  have eq : (∫ s, G N s ∂μ) = ∫ s in Icc (-R) R, cos (r*s) * trunc (-K) N s := by
    simpa only [G,μ,mul_neg,cos_neg] using
      symmetric_integral k.nn (fun s => cos (r*s) * trunc (-K) N s)
  rw [integral_add i j,eq,mul_add,k.oscillation_eq pr pn,k.neg.oscillation_eq pr pn]

end Matheron.Profile
