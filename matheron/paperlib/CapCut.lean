import CapBoundary
import Mixing
import Mathlib.Analysis.InnerProductSpace.Dual

/-! A logarithmic jump detects any open cap outside the other body.
A fixed real tilt separates the cap from all the competing mass. -/

open MeasureTheory Set Filter Metric FormalMultilinearSeries
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Matheron.SignedCaps
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S A B : Set E} {f g : E → ℝ}

theorem compare_cap (a : IsCompact A) (b : IsCompact B) (cf : Continuous f)
    (cg : Continuous g) (pos : ∀ x, 0 < f x) (ng : ∀ x, 0 ≤ g x)
    (s : Summable (fun n => moment A f g n - moment B f g n))
    {r : ℝ} (pr : 0 < r) (hr : r < 1) (sub : S ⊆ A) (ms : MeasurableSet S)
    (cut : ∀ x ∈ S, 1 < r * f x) : (∫ x in S, g x) ≤ 2 * ∫ x in B, g x := by
  have lim := log_boundary a b cf cg pos s pr hr
  have h : (∫ x in S, g x) * (Real.pi/2) - (∫ x in B, g x) * Real.pi ≤ 0 := by
    apply ge_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin] with t ht
    let z : ℂ := ↑r-↑t*Complex.I
    have hz : z.im < 0 := by simpa [z] using (show 0 < t from ht)
    let w (x : E) := 1-z*(f x:ℂ)
    have cw : Continuous w := by unfold w; fun_prop
    have posIm (x) : 0 < (w x).im := above hz (pos x)
    have cl : Continuous (fun x => Complex.log (w x)) :=
      cw.clog (fun x => Complex.mem_slitPlane_iff.mpr (Or.inr (posIm x).ne'))
    let k (x : E) := g x * Complex.arg (w x)
    have ck : Continuous k := by
      apply cg.mul
      simpa only [Function.comp_def, Complex.log_im] using Complex.continuous_im.comp cl
    have eq {T : Set E} (kt : IsCompact T) :
        (logInt T f g z).im = ∫ x in T, k x := by
      have int := ((Complex.continuous_ofReal.comp cg).mul cl).continuousOn.integrableOn_compact
        (μ := volume) kt
      have e := Complex.imCLM.integral_comp_comm int
      change (∫ x in T, ((g x : ℂ) * Complex.log (w x)).im) = (logInt T f g z).im at e
      simpa only [k,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero,Complex.log_im] using e.symm
    rw [eq a,eq b,← integral_mul_const,← integral_mul_const]
    apply sub_le_sub
    · have int := ck.continuousOn.integrableOn_compact (μ := volume) a
      refine le_trans ?_ (setIntegral_mono_set int
        (Eventually.of_forall fun x => mul_nonneg (ng x) (Complex.arg_nonneg_iff.mpr (posIm x).le))
        (Eventually.of_forall sub))
      refine setIntegral_mono_on ((cg.continuousOn.integrableOn_compact a).mono_set sub |>.mul_const _)
        (int.mono_set sub) ms fun x hx => mul_le_mul_of_nonneg_left ?_ (ng x)
      apply le_of_not_ge
      rw [Complex.arg_le_pi_div_two_iff]
      have h : (w x).re < 0 := by
        simpa [w,z] using (sub_neg.mpr (cut x hx))
      exact not_or.mpr ⟨h.not_ge,(posIm x).not_gt⟩
    · exact setIntegral_mono_on (ck.continuousOn.integrableOn_compact b)
        ((cg.continuousOn.integrableOn_compact b).mul_const _) b.measurableSet
        fun x _ => mul_le_mul_of_nonneg_left (Complex.arg_le_pi _) (ng x)
  apply le_of_mul_le_mul_right _ Real.pi_pos
  linarith only [h]

omit [MeasurableSpace E] [BorelSpace E] in
theorem separate (b : Body B) {x : E} (out : x ∉ B) :
    ∃ v : E, supportValue B 0 v < ⟪v,x⟫ := by
  obtain ⟨l,c,lt,gt⟩ := geometric_hahn_banach_closed_point b.convex b.compact.isClosed out
  let v := (InnerProductSpace.toDual ℝ E).symm l
  obtain ⟨y,hy,eq,_⟩ := b.max_support 0 v
  refine ⟨v,?_⟩
  rw [eq,sub_zero]
  simpa only [v,InnerProductSpace.toDual_symm_apply] using (lt y hy).trans gt

def level (u : E) (d : ℝ) (x : E) := Real.exp (⟪u,x⟫-d)
def weight (v : E) (x : E) := Real.exp ⟪v,x⟫

theorem recover (a : Body A) (b : Body B) (u : E) (d : ℝ)
    (s : ∀ v, Summable (fun n =>
      moment A (level u d) (weight v) n - moment B (level u d) (weight v) n))
    {x : E} (xa : x ∈ A) (xb : x ∉ B) : ⟪u,x⟫ ≤ d := by
  by_contra! h
  obtain ⟨p,hp,px⟩ := exists_between h
  obtain ⟨v,hv⟩ := separate b xb
  obtain ⟨q,hq,qx⟩ := exists_between hv
  let O := {y : E | p < ⟪u,y⟫} ∩ {y : E | q < ⟪v,y⟫}
  have op : IsOpen O := (isOpen_lt continuous_const (innerSL ℝ u).continuous).inter
    (isOpen_lt continuous_const (innerSL ℝ v).continuous)
  let V := O ∩ interior A
  have vn : V.Nonempty := by
    have ha : x ∈ closure (interior A) := by
      rw [a.convex.closure_interior_eq_closure_of_nonempty_interior a.full,a.compact.isClosed.closure_eq]
      exact xa
    exact mem_closure_iff.mp ha O op ⟨px,qx⟩
  have vo : IsOpen V := op.inter isOpen_interior
  have vs : V ⊆ A := fun _ h => interior_subset h.2
  have vf := (measure_mono vs |>.trans_lt (a.compact.measure_lt_top (μ := volume))).ne
  have vp : 0 < volume.real V := ENNReal.toReal_pos (vo.measure_pos volume vn).ne' vf
  have pos : 0 < q - b.support 0 v := sub_pos.mpr hq
  have lim := Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const pos)
  obtain ⟨t,large,pt⟩ := ((lim.eventually (eventually_gt_atTop
    (2 * volume.real B / volume.real V))).and (eventually_ge_atTop (0:ℝ))).exists
  have cf : Continuous (level u d) := by unfold level; fun_prop
  have cg : Continuous (weight (t • v)) := by unfold weight; fun_prop
  have bd := compare_cap a.compact b.compact cf cg (fun _ => Real.exp_pos _)
    (fun _ => (Real.exp_pos _).le) (s _) (Real.exp_pos (d-p))
    (Real.exp_lt_one_iff.mpr (sub_neg.mpr hp)) vs vo.measurableSet (fun y hy => by
      rw [level,← Real.exp_add,Real.one_lt_exp_iff]
      linarith only [show p < ⟪u,y⟫ from hy.1.1])
  have low : volume.real V * Real.exp (t*q) ≤ ∫ y in V, weight (t • v) y := by
    rw [← smul_eq_mul,← setIntegral_const]
    refine setIntegral_mono_on (integrableOn_const vf)
      ((cg.continuousOn.integrableOn_compact a.compact).mono_set vs) vo.measurableSet fun y hy => ?_
    rw [weight,real_inner_smul_left]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hy.1.2) pt)
  have up := (low.trans bd).trans (mul_le_mul_of_nonneg_left (b.laplace_upper v t pt) zero_le_two)
  change 2 * volume.real B / volume.real V < Real.exp (t * (q-b.support 0 v)) at large
  rw [mul_sub,Real.exp_sub] at large
  have lt := (div_lt_div_iff₀ vp (Real.exp_pos _)).mp large
  linarith only [lt,up]

end Matheron.SignedCaps
