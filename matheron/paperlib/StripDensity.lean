import StripCylinder
import StripIntegrals
import WeakStrips

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal Pointwise
noncomputable section
namespace Matheron.Surface
open Tails
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "S" => sphere (0 : V) 1
local notation "P" => V × ℝ


def slice (T : ℝ) : Set P := {p | p.2 < T}

def mirror (p : P) : P := (-p.1,p.2)

theorem mirror_meas : Measurable (mirror (n := n)) := by unfold mirror; fun_prop

/-- Keep the boundary parameter until after weak extraction. The map
to normal and depth need not be injective, even on a set of full area. -/
structure LayerSpace (n : ℕ) where
  law : Measure (↥(sphere (0 : EuclideanSpace ℝ (Fin n)) 1) × ℝ)
  project : (↥(sphere (0 : EuclideanSpace ℝ (Fin n)) 1) × ℝ) → EuclideanSpace ℝ (Fin n) × ℝ
  meas : Measurable project
  valid : ∀ᵐ p ∂law, ‖(project p).1‖ = 1 ∧ 0 < (project p).2
  finite : ∀ T, 0 ≤ T → law (project ⁻¹' slice T) ≠ ∞
  tests : ∀ (i : Fin n) (b : Cutoff), b.rOut < 1 / 2 →
    ∀ ψ : C(EuclideanSpace ℝ (Fin n),ℝ), MemLp (layerTest b ψ i ∘ project) 2 law

namespace LayerSpace
variable (A : LayerSpace n)

def density (f : Lp ℝ 2 A.law) :=
  (A.law.withDensity fun p => ENNReal.ofReal (f p)).map A.project

def paired (f : Lp ℝ 2 A.law) := A.density f + (A.density f).map mirror

theorem finite_window (v : V) : A.law (A.project ⁻¹' window v) ≠ ∞ := by
  refine ne_top_of_le_ne_top (A.finite _ (norm_nonneg v)) (measure_mono_ae ?_)
  filter_upwards [A.valid] with p hp
  have b := abs_real_inner_le_norm (A.project p).1 v
  rw [hp.1,one_mul] at b
  exact fun h => lt_of_lt_of_le h b

theorem density_apply {f : Lp ℝ 2 A.law} (pos : 0 ≤ f)
    {s : Set P} (ms : MeasurableSet s) (fin : A.law (A.project ⁻¹' s) ≠ ∞) :
    A.density f s = ENNReal.ofReal (∫ p in A.project ⁻¹' s, f p ∂A.law) := by
  let _ : IsFiniteMeasure (A.law.restrict (A.project ⁻¹' s)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr fin⟩
  have i : IntegrableOn f (A.project ⁻¹' s) A.law :=
    ((Lp.memLp f).mono_measure (Measure.restrict_le_self (s := A.project ⁻¹' s))).integrable (by norm_num)
  rw [density,Measure.map_apply A.meas ms,withDensity_apply _ (A.meas ms), ofReal_integral_eq_lintegral_ofReal i
    (ae_mono Measure.restrict_le_self ((Lp.coeFn_nonneg f).mpr pos))]

theorem paired_apply {f : Lp ℝ 2 A.law} (pos : 0 ≤ f)
    {s : Set P} (ms : MeasurableSet s) (fin : A.law (A.project ⁻¹' s) ≠ ∞) (e : mirror ⁻¹' s = s) :
    A.paired f s = ENNReal.ofReal (2 * ∫ p in A.project ⁻¹' s, f p ∂A.law) := by
  rw [paired, add_apply, Measure.map_apply mirror_meas ms, e,
    A.density_apply pos ms fin, two_mul, ENNReal.ofReal_add]
  all_goals exact integral_nonneg_of_ae (ae_mono Measure.restrict_le_self ((Lp.coeFn_nonneg f).mpr pos))

theorem window_moment {f : Lp ℝ 2 A.law} (pos : 0 ≤ f) (v : V) :
    (A.paired f).real (window v) = 2 * ∫ p in A.project ⁻¹' window v, f p ∂A.law := by
  have ms : MeasurableSet (window v) := measurableSet_lt (by fun_prop) (by fun_prop)
  have e : mirror ⁻¹' window v = window v := by ext; simp [mirror,window]
  rw [Measure.real,A.paired_apply pos ms (A.finite_window v) e,ENNReal.toReal_ofReal]
  exact mul_nonneg (by norm_num) (integral_nonneg_of_ae
    (ae_mono Measure.restrict_le_self ((Lp.coeFn_nonneg f).mpr pos)))

theorem paired_strip {f : Lp ℝ 2 A.law} (pos : 0 ≤ f) {C : ℝ} (hc : 0 ≤ C)
    (bound : ∀ T : ℝ, 0 ≤ T → (∫ p in A.project ⁻¹' slice T, f p ∂A.law) ≤ C*T) :
    Strip (A.paired f) := by
  have valid : ∀ᵐ p ∂A.density f, ‖p.1‖ = 1 ∧ 0 < p.2 := by
    rw [density,ae_map_iff A.meas.aemeasurable (by measurability)]
    exact A.valid.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  constructor
  · refine ae_add_measure_iff.mpr ⟨valid,?_⟩
    rw [ae_map_iff mirror_meas.aemeasurable (by measurability)]
    simpa [mirror] using valid
  · change (A.paired f).map mirror = A.paired f
    rw [paired,Measure.map_add _ _ mirror_meas,Measure.map_map mirror_meas mirror_meas,
      show (mirror (n := n)) ∘ mirror = id by ext <;> simp [mirror], Measure.map_id,add_comm]
  · refine ⟨ENNReal.ofReal (2*C), ENNReal.ofReal_lt_top, fun T ht => ?_⟩
    change A.paired f (slice T) ≤ _
    rw [A.paired_apply pos (show MeasurableSet (slice T) from
      measurableSet_lt measurable_snd measurable_const) (A.finite T ht) rfl,
      ← ENNReal.ofReal_mul (by positivity), mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (bound T ht) (by norm_num))

theorem paired_test {f : Lp ℝ 2 A.law} (pos : 0 ≤ f) {g : P → ℝ}
    (e : ∀ p, g (mirror p) = g p) (i : Integrable g (A.paired f)) :
    (∫ p, g p ∂A.paired f) = 2 * ∫ p, (g ∘ A.project) p * f p ∂A.law := by
  obtain ⟨a,b⟩ := integrable_add_measure.mp i
  rw [paired,integral_add_measure a b,integral_map mirror_meas.aemeasurable b.1]
  simp_rw [e, ← two_mul]
  rw [density, integral_map A.meas.aemeasurable a.1, integral_withDensity_eq_integral_toReal_smul₀
    (Lp.stronglyMeasurable f).measurable.ennreal_ofReal.aemeasurable
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  apply integral_congr_ae
  filter_upwards [(Lp.coeFn_nonneg f).mpr pos] with p hp
  rw [ENNReal.toReal_ofReal hp,smul_eq_mul,mul_comm]; rfl

end LayerSpace

end Matheron.Surface
