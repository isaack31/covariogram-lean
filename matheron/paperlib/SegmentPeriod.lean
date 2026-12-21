import PhaseShell
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Sweeping a compact convex set through one nonconstant character
period leaves its transform unchanged. No regularity of the slices is
needed. The proof uses inclusion-exclusion for adjacent intervals. -/
open Set MeasureTheory
open scoped Pointwise
noncomputable section
namespace Matheron.Boundary
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Set E} {a : E} {t s : ℝ}

def sweep (B : Set E) (a : E) (t : ℝ) :=
  {z : E | ∃ r ∈ Icc (0:ℝ) t, z-r • a ∈ B}

theorem sweep_compact (k : IsCompact B) (a : E) (t : ℝ) : IsCompact (sweep B a t) := by
  have eq : sweep B a t = B + (fun r : ℝ => r • a) '' Icc 0 t := by
    ext z
    constructor
    · rintro ⟨r,hr,hz⟩
      exact ⟨_,hz,_,⟨r,hr,rfl⟩,sub_add_cancel _ _⟩
    rintro ⟨b,hb,_,⟨r,hr,rfl⟩,rfl⟩
    exact ⟨r,hr,by simpa using hb⟩
  rw [eq]
  exact k.add (isCompact_Icc.image (continuous_id.smul continuous_const))

omit [NormedSpace ℝ E] in
private theorem shift_mem {z : E} : z ∈ shifted B a ↔ z+a ∈ B := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    simpa using hw
  exact fun h => ⟨z+a,h,add_sub_cancel_right _ _⟩

private theorem adjacent (B : Set E) (a : E) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    sweep B a t ∪ shifted (sweep B a s) (-(t • a)) = sweep B a (t+s) := by
  ext z
  rw [mem_union,shift_mem,← sub_eq_add_neg]
  constructor
  · rintro (⟨r,hr,hz⟩|⟨r,hr,hz⟩)
    · exact ⟨r,⟨hr.1,hr.2.trans (le_add_of_nonneg_right hs)⟩,hz⟩
    exact ⟨t+r,⟨add_nonneg ht hr.1,add_le_add le_rfl hr.2⟩,by rwa [add_smul,← sub_sub]⟩
  rintro ⟨r,hr,hz⟩
  rcases le_total r t with h|h
  · exact .inl ⟨r,⟨hr.1,h⟩,hz⟩
  exact .inr ⟨r-t,⟨sub_nonneg.mpr h,by linarith only [hr.2]⟩,
    by rwa [sub_sub,← add_smul,add_sub_cancel]⟩

private theorem overlap (v : Convex ℝ B) (a : E) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    sweep B a t ∩ shifted (sweep B a s) (-(t • a)) = shifted B (-(t • a)) := by
  ext z
  rw [mem_inter_iff,shift_mem,shift_mem,← sub_eq_add_neg]
  constructor
  · rintro ⟨⟨r,hr,hz⟩,⟨u,hu,hw⟩⟩
    have c : Convex ℝ {r : ℝ | z-r • a ∈ B} := by
      intro i hi j hj l m hl hm e
      have h := v (show z-i • a ∈ B from hi) (show z-j • a ∈ B from hj) hl hm e
      rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,e,one_smul,smul_smul,smul_smul,
        ← add_smul] at h
      exact h
    have m : z-(t+u) • a ∈ B := by rwa [add_smul,← sub_sub]
    exact c.ordConnected.out (x := r) (y := t+u) hz m ⟨hr.2,le_add_of_nonneg_right hu.1⟩
  intro h
  exact ⟨⟨t,⟨ht,le_rfl⟩,h⟩,⟨0,⟨le_rfl,hs⟩,by simpa using h⟩⟩

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [IsFiniteMeasureOnCompacts μ] [μ.IsAddRightInvariant] {F : E → ℂ} {c : ℂ}

private theorem swept_add (k : IsCompact B) (v : Convex ℝ B) (cf : Continuous F)
    (tw : ∀ r : ℝ, ∀ z, F (z+r • a) = Complex.exp (r • c) * F z)
    (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (∫ z in sweep B a (t+s), F z ∂μ) + Complex.exp (t • c) * (∫ z in B, F z ∂μ) =
      (∫ z in sweep B a t, F z ∂μ) + Complex.exp (t • c) * (∫ z in sweep B a s, F z ∂μ) := by
  have tr {A : Set E} (ka : IsCompact A) :
      (∫ z in shifted A (-(t • a)), F z ∂μ) = Complex.exp (t • c) * (∫ z in A, F z ∂μ) := by
    rw [← integral_indicator (shifted_compact ka _).measurableSet,
      ← integral_add_right_eq_self (μ := μ) _ (t • a),← integral_const_mul,
      ← integral_indicator ka.measurableSet]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ A <;> simp [shift_mem,hz,tw]
  have kr := shifted_compact (sweep_compact k a s) (-(t • a))
  have i : IntegrableOn F (sweep B a t) μ :=
    cf.continuousOn.integrableOn_compact (sweep_compact k a t)
  have j : IntegrableOn F (shifted (sweep B a s) (-(t • a))) μ :=
    cf.continuousOn.integrableOn_compact kr
  rw [← tr k,← tr (sweep_compact k a s),← adjacent B a ht hs,← overlap v a ht hs,
    ← integral_add_measure (i.union j) (i.mono_set inter_subset_left),
    Measure.restrict_union_add_inter _ kr.measurableSet,integral_add_measure i j]

theorem sweep_exchange (k : IsCompact B) (v : Convex ℝ B) (cf : Continuous F)
    (tw : ∀ r : ℝ, ∀ z, F (z+r • a) = Complex.exp (r • c) * F z)
    (hr : 0 ≤ t) :
    (Complex.exp c - 1) * ((∫ z in sweep B a t, F z ∂μ) - ∫ z in B, F z ∂μ) =
      (Complex.exp (t • c) - 1) * ((∫ z in sweep B a 1, F z ∂μ) - ∫ z in B, F z ∂μ) := by
  have left := swept_add (μ := μ) k v cf tw zero_le_one hr
  have right := swept_add (μ := μ) k v cf tw hr zero_le_one
  rw [add_comm (1:ℝ),one_smul] at left
  linear_combination right - left

theorem period_integral (k : IsCompact B) (v : Convex ℝ B) (cf : Continuous F)
    (tw : ∀ r : ℝ, ∀ z, F (z+r • a) = Complex.exp (r • c) * F z)
    (nz : c ≠ 0) (period : Complex.exp c = 1) :
    (∫ z in sweep B a 1, F z ∂μ) = ∫ z in B, F z ∂μ := by
  let r := (Real.pi/2)/‖c‖
  have hr : 0 < r := div_pos (half_pos Real.pi_pos) (norm_pos_iff.mpr nz)
  have ne : Complex.exp (r • c) ≠ 1 := by
    have len : ‖r • c‖ = Real.pi/2 := by
      rw [norm_smul,Real.norm_of_nonneg hr.le]
      exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr nz)
    have small := (Complex.abs_im_le_norm (r • c)).trans_eq len
    obtain ⟨lo,hi⟩ := abs_le.mp small
    have e := Complex.log_exp (show -Real.pi < (r • c).im by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
    intro h
    rw [h,Complex.log_one] at e
    exact (smul_ne_zero hr.ne' nz) e.symm
  have e := sweep_exchange (μ := μ) k v cf tw hr.le
  rw [period,sub_self,zero_mul] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left (sub_ne_zero.mpr ne))

end Matheron.Boundary
