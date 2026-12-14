import Layers

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal Pointwise
noncomputable section
namespace Matheron.Surface
open Tails
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "S" => sphere (0 : V) 1
local notation "P" => V × ℝ
variable {K : Set (EuclideanSpace ℝ (Fin n))}


/-- A finite even measure on unit normals, before adding depth. -/
structure Shell (n : ℕ) where
  law : Measure (EuclideanSpace ℝ (Fin n))
  finite : IsFiniteMeasure law
  unit : ∀ᵐ u ∂law, ‖u‖ = 1
  even : law.map Neg.neg = law

attribute [instance] Shell.finite

def Shell.cylinder (A : Shell n) := A.law.prod (volume.restrict (Ioi (0:ℝ)))

theorem Shell.strip (A : Shell n) : Strip A.cylinder := by
  constructor
  · rw [Shell.cylinder, Measure.ae_prod_iff_ae_ae (by measurability)]
    filter_upwards [A.unit] with u hu
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact ⟨hu,hs⟩
  · have e := Measure.map_prod_map A.law (volume.restrict (Ioi (0:ℝ)))
      measurable_neg (measurable_id (α := ℝ))
    rw [A.even, Measure.map_id] at e
    exact e.symm
  · refine ⟨A.law univ, measure_lt_top _ _, fun T _ => ?_⟩
    have e : {p : P | p.2 < T} = univ ×ˢ Iio T := by ext; simp
    rw [e, Shell.cylinder, Measure.prod_prod, Measure.restrict_apply measurableSet_Iio,
      inter_comm, Ioi_inter_Iio, Real.volume_Ioo, sub_zero]

theorem Shell.window (A : Shell n) (v : V) :
    A.cylinder.real (Tails.window v) = ∫ u, |⟪u,v⟫| ∂A.law := by
  have mw : MeasurableSet (Tails.window v) := by
    unfold Tails.window
    exact measurableSet_lt (by fun_prop) (by fun_prop)
  rw [Measure.real, Shell.cylinder, Measure.prod_apply mw,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => abs_nonneg _) (by fun_prop)]
  congr 1
  apply lintegral_congr
  intro u
  change (volume.restrict (Ioi (0:ℝ))) (Iio |⟪u,v⟫|) = _
  rw [Measure.restrict_apply measurableSet_Iio,inter_comm,Ioi_inter_Iio,Real.volume_Ioo,sub_zero]

theorem Shell.eval (A : Shell n) (b : Cutoff) (ψ : C(V,ℝ)) (i : Fin n) :
    (∫ p, layerTest b ψ i p ∂A.cylinder) =
      (∫ s in Ioi (0:ℝ), depthKernel b s) * ∫ u, ψ u * u i ∂A.law := by
  rw [mul_comm, ← integral_prod_mul]
  exact integral_congr_ae (.of_forall fun p => by simp only [layerTest]; ring)

theorem window_finite {μ : Measure P} (s : Strip μ) (v : V) : μ (window v) ≠ ∞ := by
  have g := s.growth.finite v 1 zero_lt_one
  simpa only [s.project_window v 1 zero_lt_one, inv_one, one_smul] using g

/-- All four window masses are finite, so matching is equivalent to an
ordinary equality of signed real moments. -/
def flux (M : LayerTrace n) (i : Fin n) (v : V) :=
  (M.pos i).real (window v) - (M.neg i).real (window v)

theorem matching_of_flux {M N : LayerTrace n}
    (h : ∀ i v, flux M i v = flux N i v) : M.Matching N := by
  intro i v
  have a := window_finite (M.upper i) v
  have b := window_finite (M.lower i) v
  have c := window_finite (N.upper i) v
  have d := window_finite (N.lower i) v
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨a,d⟩)
    (ENNReal.add_ne_top.mpr ⟨c,b⟩), ENNReal.toReal_add a d, ENNReal.toReal_add c b]
  exact sub_eq_sub_iff_add_eq_add.mp (h i v)

end Matheron.Surface
