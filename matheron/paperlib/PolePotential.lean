import BlockCost
import TruncatedKernel
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Regularized logarithmic potentials in the affine chart of (100).
A pole at infinity contributes zero. The measures of poles may have
atoms, even though the probability measure on slopes has none. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Matheron.Contact

def poleKernel (z : ℂ) (r : ℝ) : ℂ ⊕ Unit → ℝ :=
  Sum.elim (fun w => Real.log (max r (dist z w)) - Real.log (Real.sqrt (1 + ‖w‖ ^ 2)))
    (fun _ => 0)

theorem integrable_poleKernel (ν : Measure (ℂ ⊕ Unit)) [IsFiniteMeasure ν]
    (z : ℂ) {r : ℝ} (hr : 0 < r) : Integrable (poleKernel z r) ν := by
  let A := Real.log (1 + (1 + ‖z‖) / r)
  let B := Real.log (1 + r + ‖z‖)
  have meas : Measurable (poleKernel z r) := by
    unfold poleKernel
    exact Measurable.sumElim (by fun_prop) measurable_const
  refine (integrable_const (μ := ν) (|A| + |B|)).mono' meas.aestronglyMeasurable ?_
  refine Eventually.of_forall ?_
  rintro (w|w)
  · let d := max r (dist z w)
    let h := Real.sqrt (1 + ‖w‖ ^ 2)
    have h1 : 1 ≤ h := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖w‖])
    have hn : ‖w‖ ≤ h := Real.le_sqrt_of_sq_le (by linarith)
    have h2 : h ≤ 1 + ‖w‖ := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [norm_nonneg w]⟩
    have d1 : r ≤ d := le_max_left _ _
    have d2 : dist z w ≤ d := le_max_right _ _
    have dp := hr.trans_le d1
    have hp := zero_lt_one.trans_le h1
    have lower : Real.log h - Real.log d ≤ A := by
      rw [← Real.log_div hp.ne' dp.ne']
      apply Real.log_le_log (div_pos hp dp)
      have tri : ‖w‖ ≤ dist z w + ‖z‖ := by
        simpa only [dist_zero_right,dist_comm w z] using dist_triangle w z 0
      calc
        h / d ≤ (d + (1 + ‖z‖)) / d := div_le_div_of_nonneg_right
          (by linarith only [tri,h2,d2]) dp.le
        _ = 1 + (1 + ‖z‖) / d := by rw [add_div,div_self dp.ne']
        _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) hr d1)
    have upper : Real.log d - Real.log h ≤ B := by
      rw [← Real.log_div dp.ne' hp.ne']
      apply Real.log_le_log (div_pos dp hp)
      rw [div_le_iff₀ hp]
      have tri : dist z w ≤ ‖z‖ + ‖w‖ := by
        rw [dist_eq_norm]
        exact norm_sub_le _ _
      have mul := le_mul_of_one_le_right (show 0 ≤ r + ‖z‖ by positivity) h1
      refine max_le ?_ ?_ <;> nlinarith only [hn,mul,tri,norm_nonneg z,h1,hr]
    rw [Real.norm_eq_abs]
    change |Real.log d - Real.log h| ≤ _
    exact abs_le.mpr ⟨by linarith only [lower,le_abs_self A,abs_nonneg B],
      upper.trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))⟩
  · change ‖(0 : ℝ)‖ ≤ _
    rw [norm_zero]
    positivity

theorem poleKernel_limit {ν : Measure (ℂ ⊕ Unit)} [IsFiniteMeasure ν]
    {z : ℂ} {δ : ℕ → ℝ}
    (pos : ∀ n, 0 < δ n) (top : ∀ n, δ n ≤ δ 0) (lim : Tendsto δ atTop (𝓝 0))
    (h0 : Integrable (poleKernel z 0) ν) (off : ∀ᵐ w ∂ν, w ≠ Sum.inl z) :
    Tendsto (fun n => ∫ w, poleKernel z (δ n) w ∂ν) atTop (𝓝 (∫ w, poleKernel z 0 w ∂ν)) := by
  have h (n : ℕ) := integrable_poleKernel ν z (pos n)
  have mono (w : ℂ ⊕ Unit) (hw : w ≠ Sum.inl z) :
      Monotone (fun r => poleKernel z r w) := by
    rcases w with w | w
    · have hd : 0 < dist z w := dist_pos.mpr (fun e => hw (congrArg Sum.inl e.symm))
      intro a b hab
      exact sub_le_sub (Real.log_le_log (hd.trans_le (le_max_right a _))
        (max_le_max hab le_rfl)) le_rfl
    · exact fun _ _ _ => le_rfl
  refine tendsto_integral_of_dominated_convergence (μ := ν)
    (F := fun n => poleKernel z (δ n)) (f := poleKernel z 0)
    (fun w => ‖poleKernel z 0 w‖ + ‖poleKernel z (δ 0) w‖)
    (fun n => (h n).aestronglyMeasurable) (h0.norm.add (h 0).norm) ?_ ?_
  · intro n
    filter_upwards [off] with w hw
    simp only [Real.norm_eq_abs]
    have lo : poleKernel z 0 w ≤ poleKernel z (δ n) w := mono w hw (pos n).le
    have hi : poleKernel z (δ n) w ≤ poleKernel z (δ 0) w := mono w hw (top n)
    refine abs_le.mpr ⟨?_,hi.trans ((le_abs_self _).trans
      (le_add_of_nonneg_left (abs_nonneg _)))⟩
    linarith only [lo,neg_le_abs (poleKernel z 0 w),abs_nonneg (poleKernel z (δ 0) w)]
  · filter_upwards [off] with w hw
    rcases w with w | w
    · have hd : 0 < dist z w := dist_pos.mpr (fun e => hw (congrArg Sum.inl e.symm))
      apply tendsto_const_nhds.congr'
      filter_upwards [lim.eventually (gt_mem_nhds hd)] with n hn
      have lt : δ n < dist z w := hn
      simp only [poleKernel,Sum.elim_inl,max_eq_right hd.le,max_eq_right lt.le]
    · exact tendsto_const_nhds

theorem ae_avoid_poles {μ : Measure ℂ} [NullSingletonClass μ]
    (ν : ℕ → Measure (ℂ ⊕ Unit)) (mass : ∀ k, ν k univ = (k : ℝ≥0∞)) :
    ∀ᵐ z ∂μ, ∀ k, ∀ᵐ w ∂(ν k), w ≠ Sum.inl z := by
  refine ae_all_iff.mpr fun k => ?_
  have : IsFiniteMeasure (ν k) := ⟨by rw [mass]; exact ENNReal.natCast_lt_top k⟩
  have c : Set.Countable {z : ℂ | 0 < ν k {Sum.inl z}} := by
    apply Measure.countable_meas_pos_of_disjoint_iUnion (μ := ν k)
      (As := fun z : ℂ => {Sum.inl z})
    · intro z
      simpa only [Set.image_singleton] using
        (measurableSet_inl_image (β := Unit)).mpr (measurableSet_singleton z)
    · exact fun _ _ h => Set.disjoint_singleton.mpr (fun e => h (Sum.inl.inj e))
  refine (c.ae_notMem μ).mono fun z hz => ?_
  have zero : ν k {Sum.inl z} = 0 := by
    by_contra ne
    exact hz (pos_iff_ne_zero.mpr ne)
  exact measure_eq_zero_iff_ae_notMem.mp zero

/-- The factor 1/10 in (100) is included in ε. -/
def potential (ν : ℕ → Measure (ℂ ⊕ Unit)) (a : ℕ → ℝ) (ε : ℝ)
    (z : ℂ) (n k : ℕ) : ℝ :=
  a k + ∫ w, poleKernel z (ε * Real.exp (-(n : ℝ))) w ∂(ν k)

def OrderedThreshold (P : ℕ → ℝ) (t : ℝ) : Prop :=
  Monotone (fun k : ℕ => P k - P (k+1)) ∧ ∃ k : ℕ, t < P k - P (k+1)

def firstAbove (P : ℕ → ℝ) (t : ℝ) : ℕ := sInf {k : ℕ | t < P k - P (k+1)}

theorem firstAbove_cut {P : ℕ → ℝ} {t : ℝ} (h : OrderedThreshold P t) :
    Threshold P t (firstAbove P t) := by
  let S := {k : ℕ | t < P k - P (k+1)}
  have first : t < P (sInf S) - P (sInf S + 1) := Nat.sInf_mem (s := S) h.2
  intro k
  constructor
  · intro le
    exact Nat.succ_le_of_lt (lt_of_not_ge fun ge => first.not_ge ((h.1 ge).trans le))
  · intro lt
    exact le_of_not_gt (fun gt => (Nat.not_lt_of_ge (Nat.sInf_le (s := S) gt)) lt)

def radialCount (ν : ℕ → Measure (ℂ ⊕ Unit)) (a : ℕ → ℝ) (ε : ℝ)
    (z : ℂ) (n : ℕ) := firstAbove (potential ν a ε z n) (n : ℝ)

/-- The potentials in the count are the normalized logarithmic integrals.
Finiteness on a line with infinitely many zeros is used only before
smoothing. No logarithmic energy bound for μ occurs in the hypotheses. -/
theorem finite_radial {μ : Measure ℂ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (zeros : ℂ → Set ℂ) (ν : ℕ → Measure (ℂ ⊕ Unit)) (a : ℕ → ℝ)
    {ε : ℝ} (hε : 0 < ε) (mass : ∀ k, ν k univ = (k : ℝ≥0∞))
    {c : ℕ} (hc : 0 < c) {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (data : ComparisonControl μ (radialCount ν a ε) ν c C r)
    (valid : ∀ᵐ z ∂μ, ∀ n : ℕ, OrderedThreshold (potential ν a ε z n) (n : ℝ))
    (raw : ∀ᵐ z ∂μ, (zeros z).Infinite → ∀ k, Integrable (poleKernel z 0) (ν k)) :
    ∀ᵐ z ∂μ, (zeros z).Finite := by
  refine finite_lines zeros (potential ν a ε) (radialCount ν a ε) ν mass hc hC hr data
    (valid.mono fun z hz n => firstAbove_cut (hz n)) ?_
  filter_upwards [raw,ae_avoid_poles ν mass] with z hz off
  intro inf k
  have : IsFiniteMeasure (ν k) := ⟨by rw [mass]; exact ENNReal.natCast_lt_top k⟩
  let δ (n : ℕ) := ε * Real.exp (-(n : ℝ))
  have pos (n : ℕ) : 0 < δ n := mul_pos hε (Real.exp_pos _)
  have top (n : ℕ) : δ n ≤ δ 0 := by
    apply mul_le_mul_of_nonneg_left _ hε.le
    exact Real.exp_le_exp.mpr (neg_le_neg (by simp))
  have lim : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ,Function.comp_def,mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul ε
  exact ⟨_,(poleKernel_limit pos top lim (hz inf k) (off k)).const_add (a k)⟩

end Matheron.Contact
