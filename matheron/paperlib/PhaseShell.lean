import ShellLaw
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Passage from actual exponential integrals to real boundary tests.
If the section at the top is T − s, the compensating factor is exp(w s). -/
open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
variable {J : Set (X × Y)} {T : Set Y} {u : X} {s d : Y} {w : Y →L[ℝ] ℂ}

def phaseMean (J : Set (X × Y)) (u : X) (s : Y) (w : Y →L[ℝ] ℂ) (t : ℝ) : ℂ :=
  (laplace (Prod.fst '' J) (t • u))⁻¹ •
    ∫ p in J, Real.exp ⟪t • u,p.1⟫ • Complex.exp (w (p.2+s))

theorem phaseMean_shift (J : Set (X × Y)) (u : X) (s : Y) (w : Y →L[ℝ] ℂ) (t : ℝ) :
    phaseMean J u s w t = Complex.exp (w s) * phaseMean J u 0 w t := by
  unfold phaseMean
  rw [mul_smul_comm,← integral_const_mul]
  refine congrArg (fun z : ℂ => (laplace (Prod.fst '' J) (t • u))⁻¹ • z) ?_
  apply integral_congr_ae
  filter_upwards with p
  simp only [add_zero,map_add,Complex.exp_add,Complex.real_smul]
  ring

theorem phaseMean_part (k : IsCompact J) (u : X) (s : Y) (w : Y →L[ℝ] ℂ)
    (L : ℂ →L[ℝ] ℝ) (t : ℝ) :
    L (phaseMean J u s w t) = sectionMean J u s (fun z => L (Complex.exp (w z))) t := by
  let F (p : X × Y) := Real.exp ⟪t • u,p.1⟫ • Complex.exp (w (p.2+s))
  have cf : Continuous F :=
    (Real.continuous_exp.comp ((innerSL ℝ (t • u)).continuous.comp continuous_fst)).smul
      (w.continuous.comp (continuous_snd.add continuous_const)).cexp
  rw [phaseMean,map_smul,← L.integral_comp_comm (cf.continuousOn.integrableOn_compact k),
    smul_eq_mul,sectionMean,tiltedMean,div_eq_inv_mul]
  have cg : Continuous (fun p : X × Y => L (Complex.exp (w (p.2+s)))) :=
    L.continuous.comp (w.continuous.comp (continuous_snd.add continuous_const)).cexp
  have cw : Continuous (fun x : X => Real.exp ⟪t • u,x⟫) :=
    Real.continuous_exp.comp (innerSL ℝ (t • u)).continuous
  simp only [F,map_smul,smul_eq_mul]
  exact congrArg (fun r => (laplace (Prod.fst '' J) (t • u))⁻¹ * r)
    (Matheron.Contact.fibreIntegral_fubini k cg cw)

theorem shifted_integral (kt : IsCompact T) (w : Y →L[ℝ] ℂ) (a r : Y) :
    (∫ z in shifted T r, Complex.exp (w (z+a))) =
      (∫ z in T, Complex.exp (w z)) * Complex.exp (w (a-r)) := by
  rw [← integral_indicator (shifted_compact kt r).measurableSet,
    ← integral_add_right_eq_self (μ := volume) _ (-r)]
  rw [← integral_mul_const,← integral_indicator kt.measurableSet]
  apply integral_congr_ae
  filter_upwards with z
  have mem : z + -r ∈ shifted T r ↔ z ∈ T := by
    simp [shifted,sub_eq_add_neg]
  by_cases hz : z ∈ T
  · rw [indicator_of_mem (mem.mpr hz),indicator_of_mem hz,
      show z + -r + a = z + (a-r) by abel,map_add,Complex.exp_add]
  rw [indicator_of_notMem (mt mem.mp hz),indicator_of_notMem hz]

def phaseCancels (J : Set (X × Y)) (u : X) (s d : Y) (w : Y →L[ℝ] ℂ) :=
  Tendsto (fun t : ℝ => (t:ℂ) * (phaseMean J u s w t + phaseMean J (-u) d w t))
    atTop (𝓝 0)

theorem phaseCancels.test (p : phaseCancels J u s d w)
    (k : IsCompact J) (kt : IsCompact T) (zero : (∫ z in T, Complex.exp (w z)) = 0)
    (L : ℂ →L[ℝ] ℝ) : PairedTest J T u s d (fun z => L (Complex.exp (w z))) := by
  refine ⟨L.continuous.comp w.continuous.cexp,?_,?_⟩
  · intro a r
    have cg : Continuous (fun z => Complex.exp (w (z+a))) :=
      (w.continuous.comp (continuous_id.add continuous_const)).cexp
    rw [L.integral_comp_comm (cg.continuousOn.integrableOn_compact (shifted_compact kt r)),
      shifted_integral kt,zero,zero_mul,map_zero]
  · have h := (L.continuous.tendsto 0).comp p
    rw [map_zero] at h
    refine h.congr' (Eventually.of_forall fun t => ?_)
    simp only [Function.comp_apply,← Complex.real_smul,map_smul,map_add,
      phaseMean_part k,smul_eq_mul]

end Matheron.Boundary
