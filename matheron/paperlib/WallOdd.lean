import WallLimit

open Set Metric MeasureTheory Filter ConvexBody
open scoped Pointwise RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron.Wall
open Mean Surface

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {h : Body K} (B : BoundaryFrame h)
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "S" => sphere (0 : V) 1

theorem read_area (f : C(V,ℝ)) :
    areaTest (surface (body h)) f = ∫ u, f (B.dir u) ∂B.law := by
  rw [areaTest_surface,← B.image,integral_map (f := fun u : S => f u.val) B.meas.aemeasurable
    (f.continuous.comp continuous_subtype_val).aestronglyMeasurable]
  rfl

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (p : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] X)

def Confined (h : Body K) (p : V →ₗ[ℝ] X) : Prop :=
  ∀ f : C(V,ℝ), Antisymmetric f → (∀ u ∈ horizontal p, f u = 0) →
    areaTest (surface (body h)) f = 0

/-- Vanishing on odd continuous tests off a closed subspace also
localizes an odd integral to the exact subspace, even for atomic laws. -/
theorem localize (a : Confined h p) (f : C(V,ℝ)) (odd : Antisymmetric f) :
    areaTest (surface (body h)) f =
      ∫ u, (horizontal p).indicator f (B.dir u) ∂B.law := by
  let L := horizontal p
  let r (x : V) := infDist x L + infDist (-x) L
  have cr : Continuous r := (continuous_infDist_pt L).add ((continuous_infDist_pt L).comp continuous_neg)
  have zero (x : V) (hx : x ∈ L) : r x = 0 := by
    have hneg : -x ∈ L := fun w hw => by rw [inner_neg_right,hx w hw,neg_zero]
    simp [r,infDist_zero_of_mem hx,infDist_zero_of_mem hneg]
  have pos (x : V) (hx : x ∉ L) : 0 < r x := by
    have n : L.Nonempty := ⟨0,fun _ _ => inner_zero_right _⟩
    exact add_pos_of_pos_of_nonneg (((closed_horizontal p).notMem_iff_infDist_pos n).mp hx)
      infDist_nonneg
  let g (j : ℕ) : C(V,ℝ) :=
    ⟨fun x => (1 - min 1 (j * r x)) * f x,by fun_prop⟩
  have same (j) : areaTest (surface (body h)) f = ∫ u, g j (B.dir u) ∂B.law := by
    have o : Antisymmetric (f - g j) := by
      intro x
      have neg : r (-x) = r x := by unfold r;rw [neg_neg,add_comm]
      simp only [ContinuousMap.sub_apply,g,ContinuousMap.coe_mk,neg,odd x]
      ring
    have s := a (f - g j) o (fun x hx => by simp [g,zero x hx])
    rw [map_sub] at s
    rw [sub_eq_zero.mp s,read_area B]
  have bound : ∀ᶠ j in atTop, ∀ᵐ u ∂B.law, ‖g j (B.dir u)‖ ≤ ‖f (B.dir u)‖ := by
    refine .of_forall fun j => .of_forall fun u => ?_
    have hr : 0 ≤ r (B.dir u) := add_nonneg infDist_nonneg infDist_nonneg
    have k : 0 ≤ (1 : ℝ) - min 1 ((j:ℝ) * r (B.dir u)) := sub_nonneg.mpr (min_le_left _ _)
    simp only [g,ContinuousMap.coe_mk,norm_mul,Real.norm_of_nonneg k]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _
      (le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) hr)))
  have lim : ∀ᵐ u ∂B.law, Tendsto (fun j => g j (B.dir u)) atTop
      (𝓝 (L.indicator f (B.dir u))) := by
    refine .of_forall fun u => ?_
    apply tendsto_const_nhds.congr'
    by_cases h : B.dir u ∈ L
    · exact .of_forall fun j => by simp [indicator_of_mem h,g,zero _ h]
    · have up : Tendsto (fun j : ℕ => (j:ℝ) * r (B.dir u)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const (pos _ h)
      filter_upwards [up.eventually (eventually_ge_atTop 1)] with j hj
      simp [indicator_of_notMem h,g,min_eq_left hj]
  have v := tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun j =>
    ((g j).continuous.measurable.comp B.measurable_dir).aestronglyMeasurable) bound
      (B.bounded_test f.continuous).norm lim
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (.of_forall same)) v

end Matheron.Wall
