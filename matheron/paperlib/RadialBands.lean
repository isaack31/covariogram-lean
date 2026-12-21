import ConcaveChord
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Strict interlacing in every band for a chord measure with infinite support. -/
open Set Real MeasureTheory Filter
noncomputable section
namespace Matheron.Corner

/-- The order on the positive zeros can be read from the open sine intervals. -/
def Interlaces (F : ℝ → ℝ) : Prop :=
  (∀ t ∈ Ioc (0 : ℝ) π, 0 < F t) ∧
  (∀ j : ℕ, 0 < j → F (j*π) ≠ 0) ∧
  ∀ j : ℕ, 0 < j → ∃ t ∈ Ioo ((j:ℝ)*π) (((j:ℝ)+1)*π),
    F t = 0 ∧ deriv F t ≠ 0 ∧
    ∀ u ∈ Ioo ((j:ℝ)*π) (((j:ℝ)+1)*π), F u = 0 → u = t

private theorem finite_weight_zeros {j : ℕ} (hj : 0 < j) :
    {a ∈ Icc (0:ℝ) 1 | chordWeight j a = 0}.Finite := by
  have hol : AnalyticOnNhd ℝ (chordWeight j) univ := by
    intro x _
    unfold chordWeight
    fun_prop
  have nz : chordWeight j (1-1/(j:ℝ)) ≠ 0 := by
    have pos : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
    rw [chordWeight,show (j:ℝ)*π-(1-1/j)*(j*π) = π by field_simp; ring,cos_pi]
    norm_num
  have co := hol.preimage_zero_mem_codiscrete nz
  have fin := (isCompact_Icc (a := (0:ℝ)) (b := 1)).finite_sdiff_of_mem_codiscreteWithin
    (codiscreteWithin_mono (subset_univ _) co)
  exact fin.subset fun a ha => ⟨ha.1,fun h => h ha.2⟩

theorem interlacing {ρ : Measure ℝ} [SFinite ρ] {c : ℝ} (hc : 0 ≤ c)
    (hi : Integrable (fun a : ℝ => 1-a) ρ) (supp : ∀ᵐ a ∂ρ, a ∈ Icc (0:ℝ) 1)
    (spread : ∀ S : Set ℝ, S.Finite → ¬ ∀ᵐ a ∂ρ, a ∈ S) :
    Interlaces fun t => (chordRay ρ c t).re := by
  have mass : 0 < ρ (Ico 0 1) := by
    rw [pos_iff_ne_zero]
    intro e
    apply spread {1} (finite_singleton _)
    filter_upwards [supp,measure_eq_zero_iff_ae_notMem.mp e] with a ha hn
    exact ha.2.antisymm (not_lt.mp fun lt => hn ⟨ha.1,lt⟩)
  have sign (j : ℕ) (hj : 0 < j) : (-1:ℝ)^j * (chordRay ρ c (j*π)).re < 0 := by
    have nn : 0 ≤ chordWeight j := fun _ => sub_nonneg.mpr (cos_le_one _)
    have int : Integrable (chordWeight j) ρ := chord_integrable hi (j*π)
    have pos : 0 < ∫ a, chordWeight j a ∂ρ := by
      refine lt_of_le_of_ne (integral_nonneg nn) fun e => ?_
      apply spread _ (finite_weight_zeros hj)
      filter_upwards [supp,(integral_eq_zero_iff_of_nonneg nn int).mp e.symm] with a ha hz
      exact ⟨ha,hz⟩
    apply neg_of_mul_neg_right _ (sq_nonneg ((j:ℝ)*π))
    rw [chord_grid (chord_transform c hi supp) j hj]
    exact mul_neg_of_neg_of_pos (by norm_num) pos
  refine ⟨fun _ ht => chord_positive hc hi supp mass ht,?_,?_⟩
  · intro j hj ez
    exact (sign j hj).ne (mul_eq_zero_of_right _ ez)
  intro j hj
  let f (t : ℝ) := (-1:ℝ)^j * (chordRay ρ c t).re
  have cont : Continuous f := continuous_const.mul (chordRay_differentiable c hi).continuous
  have high := sign (j+1) (by omega)
  rw [pow_succ,Nat.cast_add,Nat.cast_one] at high
  have l : (j:ℝ)*π < (j+1:ℝ)*π := by linarith [pi_pos]
  obtain ⟨t,ht,eq⟩ := intermediate_value_Ioo l.le cont.continuousOn
    (show (0:ℝ) ∈ Ioo (f (j*π)) (f ((j+1:ℝ)*π)) from
      ⟨sign j hj,by dsimp only [f]; linarith only [high]⟩)
  have hz : (chordRay ρ c t).re = 0 :=
    (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ (by norm_num))
  let B := Ioo ((j:ℝ)*π) (((j:ℝ)+1)*π)
  have away (x : ℝ) (hx : x ∈ B) : sin x ≠ 0 := by
    have p := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hx.1) (by linarith only [hx.2])
    rw [sin_sub,sin_nat_mul_pi] at p
    intro e
    simp [e] at p
  have sec (x : ℝ) (hx : x ∈ B) (y : ℝ) (hy : y ∈ B) (lt : x < y) :=
    chord_secant_of_no_pole c hi supp
      (fun s hs => away s ⟨hx.1.trans_le hs.1,hs.2.trans_lt hy.2⟩) lt
  have m := add_pos_of_nonneg_of_pos hc (half_pos (chord_moment_pos hi supp mass))
  refine ⟨t,ht,hz,?_,?_⟩
  · have low := slope_at_chord_root ht.2 (away t ht) hz (chordRay_differentiable c hi t)
      (fun y hy hy' => sec t ht y ⟨ht.1.trans hy,hy'⟩ hy)
    exact (mul_ne_zero_iff.mp (m.trans_le low).ne').2
  · have mono : StrictMonoOn (chordQuotient ρ c) B := fun x hx y hy lt =>
      sub_pos.mp ((mul_pos m (sub_pos.mpr lt)).trans_le (sec x hx y hy lt))
    intro u hu ez
    exact mono.injOn hu ht (by simp [chordQuotient,ez,hz])

end Matheron.Corner
