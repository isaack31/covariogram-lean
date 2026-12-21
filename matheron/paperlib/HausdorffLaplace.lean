import PlaneTransfer
import Mathlib.Topology.MetricSpace.Closeds

/-! Continuity in a variable summand. No lower bound on the area of
the sum is needed, even at the limiting compact set. -/
open Set MeasureTheory Filter Metric TopologicalSpace
open scoped Topology Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {A B : NonemptyCompacts X} {D : Set X} {x : X} {r : ℝ}

private theorem near_sum (hx : x ∈ (A : Set X) + D) (lt : dist A B < r) :
    ∃ y ∈ (B : Set X) + D, dist x y < r := by
  obtain ⟨a,ha,d,hd,rfl⟩ := hx
  obtain ⟨b,hb,h⟩ := exists_dist_lt_of_hausdorffDist_lt ha
    (lt : hausdorffDist (A : Set X) (B : Set X) < r)
    (edist_ne_top A B)
  exact ⟨b+d,add_mem_add hb hd,by rwa [dist_add_right]⟩

private theorem inner_sum (c : Convex ℝ (B : Set X)) (k : IsCompact D) (v : Convex ℝ D)
    (hr : 0 < r) (sub : closedBall x r ⊆ (A : Set X) + D) (lt : dist A B < r) :
    x ∈ (B : Set X) + D := by
  by_contra no
  obtain ⟨f,t,below,above⟩ := geometric_hahn_banach_closed_point (c.add v)
    (B.isCompact.add k).isClosed no
  obtain ⟨z,hz,max⟩ := (isCompact_closedBall x r).exists_isMaxOn
    ⟨x,mem_closedBall_self hr.le⟩ f.continuous.continuousOn
  obtain ⟨y,hy,close⟩ := near_sum (sub hz) lt
  have inside : x + (z-y) ∈ closedBall x r := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,← dist_eq_norm]
    exact close.le
  have bound : f (x + (z-y)) ≤ f z := max inside
  rw [map_add,map_sub] at bound
  linarith only [bound,below y hy,above]

theorem continuous_laplace_add {I : Type} [MetricSpace I] (K : I → NonemptyCompacts X)
    (h : Continuous K) (cv : ∀ i, Convex ℝ (K i : Set X))
    (k : IsCompact D) (v : Convex ℝ D) (w : X →L[ℝ] ℂ) :
    Continuous fun i => Fibre.laplace ((K i : Set X) + D) w := by
  let S := fun i => (K i : Set X) + D
  let f := fun y => Complex.exp (w y)
  have cf : Continuous f := by unfold f; fun_prop
  have ks (i) : IsCompact (S i) := (K i).isCompact.add k
  have eq (i) : Fibre.laplace (S i) w = ∫ y, (S i).indicator f y :=
    (integral_indicator (ks i).measurableSet).symm
  change Continuous fun i => Fibre.laplace (S i) w
  simp_rw [eq]
  refine continuous_iff_continuousAt.mpr fun i => ?_
  let T := S i + closedBall (0:X) 1
  have kt : IsCompact T := (ks i).add (isCompact_closedBall _ _)
  have near (ε : ℝ) (pos : 0 < ε) : ∀ᶠ j in 𝓝 i, dist (K j) (K i) < ε :=
    h.continuousAt.eventually (ball_mem_nhds _ pos)
  refine continuousAt_of_dominated (bound := T.indicator (fun y => ‖f y‖))
    (.of_forall fun j => cf.aestronglyMeasurable.indicator (ks j).measurableSet) ?_
    ((integrable_indicator_iff kt.measurableSet).mpr
      (cf.norm.continuousOn.integrableOn_compact kt)) ?_
  · filter_upwards [near 1 one_pos] with j hj
    refine Eventually.of_forall fun y => ?_
    by_cases mem : y ∈ S j
    · obtain ⟨z,hz,dy⟩ := near_sum mem hj
      have mt : y ∈ T := ⟨z,hz,y-z,by
        rw [mem_closedBall,dist_zero_right,← dist_eq_norm]
        exact dy.le,by change z + (y-z) = y; rw [add_comm,sub_add_cancel]⟩
      rw [indicator_of_mem mem,indicator_of_mem mt]
    rw [indicator_of_notMem mem,norm_zero]
    exact indicator_nonneg (fun _ _ => norm_nonneg _) _
  have off : ∀ᵐ y ∂volume, y ∉ frontier (S i) := by
    simpa [ae_iff] using ((cv i).add v).addHaar_frontier volume
  filter_upwards [off] with y hy
  have iff : ∀ᶠ j in 𝓝 i, y ∈ S j ↔ y ∈ S i := by
    by_cases mem : y ∈ S i
    · have inner : y ∈ interior (S i) := by
        by_contra no
        exact hy ⟨subset_closure mem,no⟩
      obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp inner)
      filter_upwards [near r hr] with j lt
      exact iff_of_true (inner_sum (cv j) k v hr sub (by rwa [dist_comm])) mem
    obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp ((ks i).isClosed.isOpen_compl.mem_nhds mem)
    filter_upwards [near r hr] with j lt
    refine iff_of_false (fun m => ?_) mem
    obtain ⟨z,hz,close⟩ := near_sum m lt
    exact sub (show z ∈ ball y r from (dist_comm _ _).trans_lt close) hz
  change Tendsto _ _ (𝓝 ((S i).indicator f y))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [iff] with j same
  by_cases a : y ∈ S i
  · rw [indicator_of_mem a,indicator_of_mem (same.mpr a)]
  rw [indicator_of_notMem a,indicator_of_notMem (mt same.mp a)]

end Matheron.Boundary
