import MeanError

/-! No boundary smoothness or continuity of the sections is required
for this consequence of a real tilted mean at one exposed point. -/
open Set MeasureTheory Filter Matheron.Boundary
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
local notation "X₄" => EuclideanSpace ℝ (Fin 4)

variable {D : Set X₂} {J : Set (X₂ × X₄)} {n x : X₂}
    {h l : ℕ → ℝ} {M B : ℝ} {q : X₂ → ℝ}

theorem measurable_fibreVolume (k : IsCompact J) : Measurable (fibreVolume J) := by
  have up : UpperSemicontinuous (fibreVolume J) := fun y _ lt => sec4_upper k y lt
  exact up.measurable

namespace ChordFrame
variable (A : ChordFrame n)

theorem column_gap (hd : Body D) (mq : Measurable q) (bd : ∀ y ∈ D, ‖q y‖ ≤ M)
    (r m : ℝ) :
    |A.column D q r - m * chordDiameter D n r| ≤ A.column D (fun y => |q y-m|) r := by
  have fin := (A.strip_finite hd r).ne
  have int : IntegrableOn (fun t => q (A.point D r t)) (A.strip D r) := by
    refine (integrableOn_const (C := M) fin).mono' ?_ ?_
    · exact (mq.comp (A.coord.symm.measurable.comp
        (measurable_id.prodMk measurable_const))).aestronglyMeasurable
    have ms : MeasurableSet (A.strip D r) := hd.compact.measurableSet.preimage
      (A.coord.symm.measurable.comp (measurable_id.prodMk measurable_const))
    filter_upwards [ae_restrict_mem ms] with t ht using bd _ ht
  have id : m * chordDiameter D n r = ∫ _ in A.strip D r, m := by
    rw [setIntegral_const,A.length hd,smul_eq_mul,mul_comm]
  rw [column,id,← integral_sub int (integrableOn_const fin)]
  exact abs_integral_le_integral_abs

private theorem int_bound (hd : Body D) (mq : Measurable q)
    (bd : ∀ y ∈ D, ‖q y‖ ≤ M) (pm : 0 ≤ M) {a b : ℝ} (pb : 0 < b)
    (growth : ∀ u > (0:ℝ), |rescaledChord D n a b u| ≤ B*(1+u)) :
    IntegrableOn (fun u => Real.exp (-u) * (A.column D q (a*u)/b)) (Ioi 0) := by
  have meas : Measurable (fun u => A.column D q (a*u)) :=
    (A.measurable_column hd mq).comp (measurable_const.mul measurable_id)
  refine (laplace_envelope.const_mul (M*B)).mono' ?_ ?_
  · exact ((Real.measurable_exp.comp measurable_id.neg).mul (meas.div_const b)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,norm_div,Real.norm_of_nonneg pb.le]
  have sub := (div_le_div_of_nonneg_right (A.column_bound hd bd (a*u)) pb.le)
  rw [mul_div_assoc] at sub
  have cmp := (le_abs_self _).trans (growth u hu)
  exact (mul_le_mul_of_nonneg_left (sub.trans (mul_le_mul_of_nonneg_left cmp pm))
    (Real.exp_pos _).le).trans_eq (by ring)

/-- A real tilted average controls the full weighted error before any extraction. -/
theorem error_moment (hd : Body D) (mq : Measurable q) (iq : IntegrableOn q D)
    (bd : ∀ y ∈ D, ‖q y‖ ≤ M) (pos : ∀ y, 0 ≤ q y)
    (avg : Tendsto (tiltedMean D n q) atTop (𝓝 0))
    (ph : ∀ᶠ j in atTop, 0 < h j) (pl : ∀ j, 0 < l j)
    (zero : Tendsto h atTop (𝓝 0))
    (growth : ∀ᶠ j in atTop, ∀ u > (0:ℝ), |rescaledChord D n (h j) (l j) u| ≤ B*(1+u)) :
    let F (j : ℕ) (u : ℝ) := Real.exp (-u)*(A.column D q (h j*u)/l j)
    (∀ᶠ j in atTop, IntegrableOn (F j) (Ioi 0)) ∧
      Tendsto (fun j => ∫ u in Ioi (0:ℝ), ‖F j u‖) atTop (𝓝 0) := by
  intro F
  let G (j : ℕ) (u : ℝ) := Real.exp (-u)*rescaledChord D n (h j) (l j) u
  have nn (u : ℝ) : 0 ≤ A.column D q u := integral_nonneg fun _ => pos _
  have ls : Tendsto (fun j => (h j)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨zero,ph⟩)
  have lim := (avg.comp ls).norm.mul_const
    (∫ u in Ioi (0:ℝ), B*(Real.exp (-u)*(1+u)))
  rw [norm_zero,zero_mul] at lim
  obtain ⟨y,hy⟩ := hd.full.mono interior_subset
  have pm := (norm_nonneg _).trans (bd y hy)
  have ii : ∀ᶠ j in atTop, IntegrableOn (F j) (Ioi 0) := by
    filter_upwards [growth] with j g
    exact A.int_bound hd mq bd pm (pl j) g
  have small : Tendsto (fun j => ∫ u in Ioi (0:ℝ), ‖F j u‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) ?_ lim
    filter_upwards [growth,ph] with j g p
    have dom : ‖∫ u in Ioi (0:ℝ), G j u‖ ≤ ∫ u in Ioi (0:ℝ), B*(Real.exp (-u)*(1+u)) := by
      refine norm_integral_le_of_norm_le (laplace_envelope.const_mul B) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [show G j u = Real.exp (-u)*rescaledChord D n (h j) (l j) u from rfl,norm_mul,
        Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (g u hu) (Real.exp_pos _).le).trans_eq (by ring)
    have abs (u : ℝ) : ‖F j u‖ = F j u :=
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg (nn _) (pl j).le))
    simp_rw [abs]
    unfold F
    rw [A.moment hd iq p (pl j)]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs,norm_mul]
    exact mul_le_mul_of_nonneg_left dom (norm_nonneg _)
  exact ⟨ii,small⟩

/-- Taking a single Laplace moment of the absolute column error
suffices to select a common subsequence of depths. -/
theorem error_limit (hd : Body D) (mq : Measurable q) (iq : IntegrableOn q D)
    (bd : ∀ y ∈ D, ‖q y‖ ≤ M) (pos : ∀ y, 0 ≤ q y)
    (avg : Tendsto (tiltedMean D n q) atTop (𝓝 0))
    (ph : ∀ᶠ j in atTop, 0 < h j) (pl : ∀ j, 0 < l j)
    (zero : Tendsto h atTop (𝓝 0))
    (growth : ∀ᶠ j in atTop, ∀ u > (0:ℝ), |rescaledChord D n (h j) (l j) u| ≤ B*(1+u)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)),
      Tendsto (fun j => A.column D q (h (φ j)*u) / l (φ j)) atTop (𝓝 0) := by
  obtain ⟨ii,small⟩ := A.error_moment hd mq iq bd pos avg ph pl zero growth
  obtain ⟨φ,hφ,limφ⟩ := ae_zero_of_int ii small
  refine ⟨φ,hφ,?_⟩
  filter_upwards [limφ] with u hu
  simpa only [mul_div_cancel_left₀ _ (Real.exp_pos _).ne',zero_div] using
    hu.div_const (Real.exp (-u))

/-- The convergence of the unweighted chord profile and the tilted
average of four-dimensional section volumes imply convergence of the
actual rescaled columns along a subsequence. -/
theorem volume_trace (k : IsCompact J) (hd : Body D) (proj : Prod.fst '' J = D)
    (face : ∀ y ∈ D, ⟪n,y⟫ = hd.support 0 n → y = x)
    (avg : Tendsto (tiltedMean D n (fibreVolume J)) atTop (𝓝 (fibreVolume J x)))
    (ph : ∀ᶠ j in atTop, 0 < h j) (pl : ∀ j, 0 < l j) (zero : Tendsto h atTop (𝓝 0))
    (growth : ∀ᶠ j in atTop, ∀ u > (0:ℝ), |rescaledChord D n (h j) (l j) u| ≤ B*(1+u))
    {H : ℝ → ℝ}
    (conv : ∀ u > 0, Tendsto (fun j => rescaledChord D n (h j) (l j) u) atTop (𝓝 (H u))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)),
      Tendsto (fun j => A.column D (fibreVolume J) (h (φ j)*u) / l (φ j)) atTop
        (𝓝 (fibreVolume J x * H u)) := by
  obtain ⟨iq,L,bq⟩ := fibreVolume_bounds k
  rw [proj] at iq bq
  have mq := measurable_fibreVolume k
  have ir : IntegrableOn (fun _ => fibreVolume J x) D :=
    integrableOn_const hd.compact.measure_lt_top.ne
  have meas : Measurable (fun y => |fibreVolume J y - fibreVolume J x|) :=
    continuous_abs.measurable.comp (mq.sub measurable_const)
  obtain ⟨φ,hφ,lim⟩ := A.error_limit hd meas (iq.sub ir).abs
    (M := L+‖fibreVolume J x‖) (fun y hy => by
      rw [Real.norm_eq_abs,abs_abs,← Real.norm_eq_abs]
      exact (norm_sub_le _ _).trans (add_le_add_left (bq y hy) _)) (fun _ => abs_nonneg _)
    (tilt_absolute k hd proj face avg) ph pl zero growth
  refine ⟨φ,hφ,?_⟩
  filter_upwards [lim,ae_restrict_mem measurableSet_Ioi] with u hu pu
  have tgt := ((conv u pu).comp hφ.tendsto_atTop).const_mul (fibreVolume J x)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using tgt.sub hu) (by simpa only [add_zero] using tgt.add hu) ?_ ?_
  · filter_upwards with j
    simp only [Function.comp_apply,rescaledChord,← mul_div_assoc,← sub_div]
    refine div_le_div_of_nonneg_right ?_ (pl _).le
    linarith only [(abs_le.mp (A.column_gap hd mq bq (h (φ j)*u) (fibreVolume J x))).1]
  filter_upwards with j
  simp only [Function.comp_apply,rescaledChord,← mul_div_assoc,← add_div]
  refine div_le_div_of_nonneg_right ?_ (pl _).le
  linarith only [(abs_le.mp (A.column_gap hd mq bq (h (φ j)*u) (fibreVolume J x))).2]

end ChordFrame
end Matheron.Contact
