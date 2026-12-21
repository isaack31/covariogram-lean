import ProfileEnergy
import WindowBound

/-! Compare the smaller window with the second scale on the larger
one. The difference of the spatial cuts costs exactly the difference
of their lengths. All Plancherel calculations are on finite sets. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact
open MeasureTheory
open scoped FourierTransform ENNReal

namespace Window
variable {J K : Set ℝ} {φ : ℝ → ℝ} {a p R e : ℝ} {A B : ℝ → ℂ}

def H (J : Set ℝ) (φ : ℝ → ℝ) (a ξ : ℝ) := profileWave J φ a (-2 * Real.pi * ξ)

theorem energy (m : MeasurableSet J) (fin : volume J ≠ ⊤)
    (hφ : Measurable φ) (ha : 0 < a) :
    Integrable (fun ξ => ‖H J φ a ξ‖ ^ 2) ∧
      (∫ ξ, ‖H J φ a ξ‖ ^ 2) = a * volume.real J := by
  obtain ⟨i,s⟩ := scaled_phase_lp m fin hφ ha
  have t := i.memLp_fourier_two s
  have eq : H J φ a = 𝓕 (scaledPhase J φ a) :=
    funext fun ξ => (scaled_phase_fourier m φ ha ξ).symm
  rw [eq]
  refine ⟨t.norm.integrable_sq, ?_⟩
  rw [integral_sq_norm t, i.eLpNorm_fourier_two_eq s, ← integral_sq_norm s,
    scaled_phase_energy m φ ha]

theorem difference (m : MeasurableSet J) (fin : volume K ≠ ⊤) (sub : J ⊆ K)
    (hφ : Measurable φ) (ξ : ℝ) :
    H (K \ J) φ 1 ξ = H K φ 1 ξ - H J φ 1 ξ := by
  let f (u : ℝ) := Complex.exp (↑((1:ℝ) * ((-2 * Real.pi * ξ)*u - φ u)) * Complex.I)
  have int : IntegrableOn f K := by
    let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr fin
    refine (integrable_const (1:ℝ)).mono' ?_ (Eventually.of_forall fun u => ?_)
    · exact (((Complex.continuous_ofReal.measurable.comp
        (measurable_const.mul ((measurable_const.mul measurable_id).sub hφ))).mul
          measurable_const).cexp).aestronglyMeasurable
    · exact (Complex.norm_exp_ofReal_mul_I _).le
  unfold H profileWave
  rw [setIntegral_sdiff m int sub, mul_sub]

/-- Inner errors come from the two discarded tails at the larger cut.
The outer leakage only involves the first scale on the smaller cut. -/
structure Estimates (J K : Set ℝ) (φ : ℝ → ℝ) (a R e : ℝ) (A B : ℝ → ℂ) : Prop where
  radius : 0 < R
  first : ∀ ξ : ℝ, |ξ| ≤ R → ‖A (-2*Real.pi*ξ) - H K φ 1 ξ‖ ≤ e
  second : ∀ ξ : ℝ, |ξ| ≤ R → ‖B (-2*Real.pi*ξ) - H K φ a ξ‖ ≤ e
  outside : ∀ ξ : ℝ, R < |ξ| → |ξ| * ‖H J φ 1 ξ‖ ≤ R * e

theorem step (hφ : Measurable φ) (ha : 0 < a) (hp : 1 < p)
    (m : MeasurableSet J) (m' : MeasurableSet K) (fin : volume K ≠ ⊤) (sub : J ⊆ K)
    (est : Estimates J K φ a R e A B) (eq : ∀ t, ‖A t‖ = ‖B t‖) :
    (1 + cost p) * volume.real J ≤
      (p * a + cost p) * volume.real K + 8 * cost p * Real.pi * (e ^ 2 * R) := by
  obtain ⟨i,u⟩ := energy m (measure_ne_top_of_subset sub fin) hφ zero_lt_one
  obtain ⟨j,v⟩ := energy m' fin hφ ha
  obtain ⟨k,w⟩ := energy (m'.diff m) (measure_ne_top_of_subset sdiff_subset fin) hφ zero_lt_one
  have h := integral_mono i (((j.const_mul p).add (k.const_mul (cost p))).add
    ((integrable est.radius).const_mul (8 * cost p * e ^ 2))) (by
      intro ξ
      refine pointwise hp est.radius (norm_nonneg _) ?_ (est.outside ξ)
      intro hξ
      rw [difference m fin sub hφ]
      have f := (norm_sub_norm_le (H K φ 1 ξ) (A (-2*Real.pi*ξ))).trans
        ((norm_sub_rev _ _).le.trans (est.first ξ hξ))
      have g := (norm_sub_norm_le (B (-2*Real.pi*ξ)) (H K φ a ξ)).trans (est.second ξ hξ)
      have t := norm_sub_norm_le (H J φ 1 ξ) (H K φ 1 ξ)
      rw [norm_sub_rev] at t
      linarith only [f,g,t,eq (-2*Real.pi*ξ)])
  rw [integral_add' ((j.const_mul p).add (k.const_mul (cost p)))
        ((integrable est.radius).const_mul _),
    integral_add' (j.const_mul p) (k.const_mul (cost p)),
    integral_const_mul, integral_const_mul, integral_const_mul, integral est.radius,
    u, v, w, measureReal_sdiff sub m fin] at h
  linarith only [h]

end Window

end Matheron.Contact
