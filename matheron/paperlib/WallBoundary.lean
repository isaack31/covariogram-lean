import WallLayers

open Set Metric MeasureTheory Filter ConvexBody
open scoped Pointwise RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron.Wall
open Mean Surface
open Convex TauCeti
variable {J : Set Product} {b : Body (base J)} (D : BoundaryFrame b) {c : ℝ}

/-- Constancy for arc length, with no choice of normals in the statement. -/
def BoundaryValue (J : Set Product) (c : ℝ) : Prop :=
  ∀ᵐ x ∂(μHE[1] : Measure Plane).restrict (frontier (base J)), fibre J x = c

theorem boundary_value_ae (k : IsCompact J) (a : BoundaryValue J c) :
    ∀ᵐ v ∂D.law, fibre J (D.point v) = c := by
  have e := D.area (by decide)
  change D.law.map D.point = (μHE[1] : Measure Plane).restrict (frontier (base J)) at e
  unfold BoundaryValue at a
  rw [← e,ae_map_iff D.point.continuous.aemeasurable
    (measurableSet_eq_fun (fibre_meas k) measurable_const)] at a
  exact a

theorem test_zero (k : IsCompact J) (a : BoundaryValue J c) : boundaryIntegral D c = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [boundary_value_ae D k a] with v hv
  rw [hv,sub_self,zero_mul]
  rfl

include D in
theorem lower_of_trace (k : IsCompact J) (v : Convex ℝ J) (a : BoundaryValue J c) :
    0 ≤ c ∧ ∀ x ∈ base J, c ≤ fibre J x := by
  let μ := (volume : Measure Plane).toSphere
  let w := fun u => ENNReal.ofReal (D.radius u ^ (2 - 1) / D.cosine u)
  have m : Measurable w := ((D.radius_meas.pow_const _).div D.cosine_meas).ennreal_ofReal
  have ae : ∀ᵐ u ∂μ, fibre J (D.point u) = c := by
    have e := boundary_value_ae D k a
    rw [show D.law = μ.withDensity w from D.polar,ae_withDensity_iff m] at e
    filter_upwards [e] with u hu
    exact hu (ENNReal.ofReal_pos.mpr
      (div_pos (pow_pos (D.radius_pos u) _) (D.cosine_pos u))).ne'
  let : Nonempty (sphere (0:Plane) 1) := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  obtain ⟨u,hu⟩ := ae.exists
  refine ⟨hu ▸ (show 0 ≤ fibre J (D.point u) from measureReal_nonneg),?_⟩
  have cl : IsClosed (layer J c) := (layer_compact k c).isClosed
  have all : μ.support ⊆ D.point ⁻¹' layer J c :=
    Measure.support_subset_of_isClosed (cl.preimage D.point.continuous)
      (ae.mono fun u h => ⟨D.inside u,h.ge⟩)
  rw [Measure.support_eq_univ] at all
  have front : frontier (base J) ⊆ layer J c := by
    intro x hx
    have mem : -D.centre + x ∈ frontier (D.centred : Set Plane) := by
      have pre : (D.centred : Set Plane) = (Homeomorph.addLeft D.centre) ⁻¹' base J :=
        Set.ext fun y => D.centred_iff y
      rw [pre,← Homeomorph.preimage_frontier]
      change D.centre + (-D.centre+x) ∈ frontier (base J)
      rwa [add_neg_cancel_left]
    rw [← range_radialBoundaryMap D.centred.isCompact D.centred.convex D.zero] at mem
    obtain ⟨r,hr⟩ := mem
    have eq : D.point r = x := by rw [D.chart,hr,add_neg_cancel_left]
    rw [← eq]
    exact all (mem_univ r)
  have ext : (base J).extremePoints ℝ ⊆ layer J c := fun x hx =>
    front ⟨subset_closure hx.1,fun i =>
      Set.disjoint_left.mp (disjoint_interior_extremePoints _) i hx⟩
  have l := closure_minimal (convexHull_min ext (layer_convex k v c)) cl
  rw [closure_convexHull_extremePoints b.compact b.convex] at l
  exact fun _ h => (l h).2

end Matheron.Wall
