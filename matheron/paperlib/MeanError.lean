import ColumnTilt
import DensityLimit
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! A single real mean controls the absolute error of the fibre
volumes over the whole family of rescaled chords. -/
open Set MeasureTheory Filter Matheron.Boundary
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
local notation "X₄" => EuclideanSpace ℝ (Fin 4)

variable {D : Set X₂} {J : Set (X₂ × X₄)} {n x : X₂}

theorem tilt_absolute (k : IsCompact J) (hd : Body D) (proj : Prod.fst '' J = D)
    (face : ∀ y ∈ D, ⟪n,y⟫ = hd.support 0 n → y = x)
    (avg : Tendsto (tiltedMean D n (fibreVolume J)) atTop (𝓝 (fibreVolume J x))) :
    Tendsto (tiltedMean D n (fun y => |fibreVolume J y - fibreVolume J x|)) atTop (𝓝 0) := by
  subst D
  let q := fibreVolume J
  obtain ⟨iq,L,bq⟩ := fibreVolume_bounds k
  change IntegrableOn q _ at iq
  have ir : IntegrableOn (fun _ => q x) (Prod.fst '' J) :=
    integrableOn_const hd.compact.measure_lt_top.ne
  have a := deficit_tilt hd iq avg 1
  simp only [one_mul] at a
  let f (y : X₂) := (↑|q y - q x| : ℂ)
  have diff (y : X₂) : ‖f y - f x‖ = |q y - q x| := by simp [f]
  have lim := tilted_complex_of_deficit hd n x face (f := f) (iq.sub ir).abs.ofReal
    (ir.sub iq) a (M := 2*L) (by
      intro ε p
      filter_upwards [sec4_upper k x (lt_add_of_pos_right (q x) (half_pos p))] with y hy _
      rw [diff,Pi.sub_apply]
      change q y < q x + ε/2 at hy
      rcases le_total (q x) (q y) with l | l
      · rw [abs_of_nonneg (sub_nonneg.mpr l)]
        linarith
      rw [abs_of_nonpos (sub_nonpos.mpr l)]
      linarith) (by
      intro y hy
      rw [diff,Pi.sub_apply]
      have h := bq y hy
      change ‖q y‖ ≤ L at h
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ q y from measureReal_nonneg)] at h
      have pos : 0 ≤ q x := measureReal_nonneg
      rcases le_total (q x) (q y) with l | l
      · rw [abs_of_nonneg (sub_nonneg.mpr l)]
        linarith
      rw [abs_of_nonpos (sub_nonpos.mpr l)]
      linarith [show 0 ≤ q y from measureReal_nonneg])
  have re := Complex.continuous_re.continuousAt.tendsto.comp lim
  simp only [f,Function.comp_def,sub_self,abs_zero,Complex.ofReal_zero,Complex.zero_re,
    ← Complex.ofReal_mul,integral_complex_ofReal,← Complex.ofReal_div,Complex.ofReal_re] at re
  exact re

namespace ChordFrame

variable (A : ChordFrame n) {q : X₂ → ℝ} {M : ℝ}

theorem measurable_column (hd : Body D) (mq : Measurable q) :
    Measurable (A.column D q) := by
  let F (z : ℝ × ℝ) := A.point D z.1 z.2
  have mf : Measurable F :=
    A.coord.symm.measurable.comp (measurable_snd.prodMk (measurable_const.sub measurable_fst))
  have comp : Measurable ((D.indicator q) ∘ F) :=
    (mq.indicator hd.compact.measurableSet).comp mf
  have eq : A.column D q = fun r => ∫ t : ℝ, ((D.indicator q) ∘ F) (r,t) := by
    funext r
    have ms : MeasurableSet (A.strip D r) := hd.compact.measurableSet.preimage
      (mf.comp (measurable_const.prodMk measurable_id))
    rw [column,← integral_indicator ms]
    rfl
  rw [eq]
  exact comp.stronglyMeasurable.integral_prod_right'.measurable

theorem strip_finite (hd : Body D) (r : ℝ) : volume (A.strip D r) < ⊤ := by
  have b : Bornology.IsBounded (A.strip D r) := by
    have sub : A.strip D r ⊆ (fun y => ⟪A.basis 0,y⟫) '' D := by
      intro t ht
      exact ⟨A.point D r t,ht,(Prod.mk.inj ((A.eq _).symm.trans
        (A.coord.apply_symm_apply _))).1⟩
    exact (hd.compact.image (continuous_const.inner continuous_id)).isBounded.subset sub
  exact b.measure_lt_top


theorem column_bound (hd : Body D) (bd : ∀ y ∈ D, ‖q y‖ ≤ M) (r : ℝ) :
    ‖A.column D q r‖ ≤ M * chordDiameter D n r := by
  rw [← A.length hd]
  exact norm_setIntegral_le_of_norm_le_const (A.strip_finite hd r) fun t ht => bd _ ht

end ChordFrame

theorem laplace_envelope :
    IntegrableOn (fun u : ℝ => Real.exp (-u)*(1+u)) (Ioi 0) := by
  have p : 0 < (1:ℂ).re := by simp
  refine ((decay_integrable p).norm.add (laplace_linear p).1.norm).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  simp only [Pi.add_apply,norm_mul,decay,Complex.norm_exp,neg_mul,one_mul,Complex.neg_re,
    Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0 < u from hu)]
  ring

theorem ae_zero_of_int {F : ℕ → ℝ → ℝ}
    (i : ∀ᶠ j in atTop, IntegrableOn (F j) (Ioi 0))
    (lim : Tendsto (fun j => ∫ u in Ioi (0:ℝ), ‖F j u‖) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ u ∂volume.restrict (Ioi (0:ℝ)),
      Tendsto (fun j => F (φ j) u) atTop (𝓝 0) := by
  have h : TendstoInMeasure (volume.restrict (Ioi 0)) F atTop (0 : ℝ → ℝ) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    have m := ENNReal.continuous_ofReal.continuousAt.tendsto.comp lim
    rw [ENNReal.ofReal_zero] at m
    refine m.congr' ?_
    filter_upwards [i] with j hj
    rw [Function.comp_apply,sub_zero,eLpNorm_one_eq_lintegral_eNorm hj.1,
      ofReal_integral_norm_eq_lintegral_eNorm hj]
  exact h.exists_seq_tendsto_ae

end Matheron.Contact
