import PhysicalCut
import DampedSlab

/-! Estimates for removing a positive damping from the integral on
an actual chart. Both endpoint caps are closed, as in SlabChart.cut. -/
open Set MeasureTheory Filter Real Matheron.Contact.Oscillation
open scoped Topology
noncomputable section
namespace Matheron.Contact.Tangential.SlabChart

def attenuate (A : SlabChart) (a : ℝ) : SlabChart :=
  ⟨A.body,A.exponent + ((-a) •
    (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ Five))).toContinuousAffineMap⟩

def frontCap (A : SlabChart) (T : ℝ) := A.body ∩ {z | z.1 ≤ T}
def backCap (A : SlabChart) (W T : ℝ) := A.body ∩ {z | W-T ≤ z.1}

variable {A : SlabChart} {W q C L R a r T : ℝ}

theorem weight_at (A : SlabChart) (a : ℝ) (z : Chart) :
    complexWeight (A.attenuate a).exponent z =
      (damp a z.1:ℂ) * complexWeight A.exponent z := by
  change Complex.I * Complex.exp (A.exponent z + (-a) • (z.1:ℂ)) = _
  rw [Complex.real_smul,Complex.exp_add]
  simp only [damp,complexWeight,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_mul,neg_mul]
  ring

theorem value_at (A : SlabChart) (a W R : ℝ) :
    (A.attenuate a).value W R = A.dampedValue a W R := by
  rw [value,show complexWeight (A.attenuate a).exponent =
    fun z => (damp a z.1:ℂ) * complexWeight A.exponent z from funext (weight_at A a)]
  rfl

private theorem pointwise (v : A.Valid W q C L) (ha : 0 ≤ a) (hr : 0 ≤ r)
    {z : Chart} (hz : z ∈ A.body) (p : 0 ≤ z.1) {y : ℝ} (low : y ≤ z.1) :
    ‖(A.attenuate (a+r)).integrand z - (A.attenuate a).integrand z‖ ≤
      min (r*z.1) 1 * (damp a y * exp L) := by
  have eq : damp (a+r) z.1 = damp a z.1 * damp r z.1 := by
    unfold damp
    rw [← exp_add]
    ring_nf
  have b : |damp r z.1 - 1| ≤ min (r*z.1) 1 := by
    have le : damp r z.1 ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr p))
    rw [abs_of_nonpos (sub_nonpos.mpr le)]
    unfold damp
    exact le_min (by linarith only [add_one_le_exp (-(r*z.1))]) (by linarith only [exp_pos (-(r*z.1))])
  have e : (A.attenuate (a+r)).integrand z - (A.attenuate a).integrand z =
      ((damp r z.1 - 1 : ℝ):ℂ) * ((damp a z.1 : ℂ) * A.integrand z) := by
    rw [integrand,integrand,integrand,weight_at,weight_at,eq,Complex.ofReal_mul,
      Complex.ofReal_sub,Complex.ofReal_one]
    ring
  rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine mul_le_mul b ?_ (norm_nonneg _) (le_trans (abs_nonneg _) b)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0 < damp a z.1 from exp_pos _)]
  refine mul_le_mul (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left low ha)))
    ?_ (norm_nonneg _) (exp_pos _).le
  rw [integrand,norm_mul,norm_E,one_mul,complexWeight,norm_mul,Complex.norm_I,one_mul]
  exact (Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr (v.bounded z hz))

private theorem cap_change (v : A.Valid W q C L) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (pos : ∀ z ∈ A.body, 0 ≤ z.1) {D : Set Chart} (sub : D ⊆ A.body) {b y : ℝ}
    (low : ∀ z ∈ D, y ≤ z.1) (upper : ∀ z ∈ D, min (r*z.1) 1 ≤ b) :
    ‖(∫ z in D, (A.attenuate (a+r)).integrand z) - ∫ z in D, (A.attenuate a).integrand z‖ ≤
      b * (damp a y * exp L) * volume.real D := by
  have int (s : ℝ) : IntegrableOn (A.attenuate s).integrand D :=
    ((A.attenuate s).continuous_integrand.continuousOn.integrableOn_compact
      v.compact).mono_set sub
  rw [← integral_sub (int _) (int _)]
  apply norm_setIntegral_le_of_norm_le_const
    ((measure_mono sub).trans_lt v.compact.measure_lt_top)
  exact fun z hz => (pointwise v ha hr (sub hz) (pos z (sub hz)) (low z hz)).trans
    (mul_le_mul_of_nonneg_right (upper z hz) (mul_nonneg (exp_pos _).le (exp_pos _).le))

def ends (A : SlabChart) (W T : ℝ) :=
  (∫ z in A.frontCap T, A.integrand z) + ∫ z in A.backCap W T, A.integrand z

theorem ends_change (v : A.Valid W q C L) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (pos : ∀ z ∈ A.body, 0 ≤ z.1) (T : ℝ) :
    ‖(A.attenuate (a+r)).ends W T - (A.attenuate a).ends W T‖ ≤
      r*T * exp L * volume.real (A.frontCap T) +
        exp L * (damp a (W-T) * volume.real (A.backCap W T)) := by
  unfold ends
  rw [add_sub_add_comm]
  apply (norm_add_le _ _).trans
  have front := cap_change v ha hr pos (D := A.frontCap T) (y := 0)
    inter_subset_left (fun z hz => pos z hz.1) (fun z hz => (min_le_left _ _).trans
    (mul_le_mul_of_nonneg_left hz.2 hr))
  rw [show damp a 0 = 1 by simp [damp],one_mul] at front
  refine add_le_add front ?_
  have ch := cap_change v ha hr pos (D := A.backCap W T)
    inter_subset_left (y := W-T) (fun _ h => h.2) (fun _ _ => min_le_right _ _)
  rw [one_mul,mul_comm (damp a _),mul_assoc] at ch
  exact ch

theorem cut_average (A : SlabChart) (hc : IsCompact A.body) (wide : 2*R+2*π ≤ W) :
    A.total = (A.ends W R + A.ends W (R+π))/2 + A.value W R := by
  unfold value pairedBlock ends frontCap backCap
  rw [← cut hc (show 2*R ≤ W by linarith [pi_pos]),
    show W-R-π = W-(R+π) by ring,
    ← cut hc (show 2*(R+π) ≤ W by linarith)]
  ring

end Matheron.Contact.Tangential.SlabChart
