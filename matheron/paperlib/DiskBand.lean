import CommonBand
import ArcAngles
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Topology.Separation.Connected

/-! Rotational invariance and uniqueness inside an open band make
its frequency independent of direction on the unit disk. -/
open Set MeasureTheory Metric Filter ConvexBody Matheron.Boundary Matheron.Liu
  Matheron.Mean Matheron.Spectrum Matheron.FourRays
open scoped Real RealInnerProductSpace Pointwise Topology
noncomputable section
namespace Matheron.DoubleTilt.Disk
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "D" => Metric.closedBall (0:X) 1

theorem data : Body D ∧ -D = D ∧ ¬ FiniteHull D := by
  refine ⟨⟨convex_closedBall _ _, isCompact_closedBall _ _, 0,
    mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ zero_lt_one)⟩, ?_, ?_⟩
  · ext x
    simp [Metric.mem_closedBall]
  rintro ⟨S,fin,eq⟩
  have dim : 1 < Module.rank ℝ X := by
    apply Module.one_lt_rank_of_one_lt_finrank
    rw [finrank_euclideanSpace_fin]
    decide
  have con := isConnected_sphere dim (0:X) zero_le_one
  obtain ⟨x,hx⟩ := con.nonempty
  have nx : x ≠ 0 := by rintro rfl; simp at hx
  have pair : -x ≠ x := by
    intro e
    have a := congrArg (fun y => ⟪y,x⟫) e
    change ⟪-x,x⟫ = ⟪x,x⟫ at a
    rw [inner_neg_left] at a
    linarith [real_inner_self_pos.mpr nx]
  have inf := con.isPreconnected.infinite_of_nontrivial
    ⟨-x,by simpa [mem_sphere] using hx,x,hx,pair⟩
  apply inf
  apply fin.subset
  intro z hz
  apply extremePoints_convexHull_subset (𝕜 := ℝ)
  rw [← eq,mem_extremePoints_iff_left]
  refine ⟨sphere_subset_closedBall hz,?_⟩
  intro a ha b hb hzab
  by_cases e : a = b
  · rw [← e,openSegment_same] at hzab
    exact (mem_singleton_iff.mp hzab).symm
  have hi := (strictConvex_closedBall ℝ (0:X) 1).openSegment_subset ha hb e hzab
  rw [interior_closedBall _ one_ne_zero] at hi
  exact ((ne_of_lt (mem_ball.mp hi)) (mem_sphere.mp hz)).elim

private theorem coord {u : X} (hu : ‖u‖ = 1) (g : ℝ → ℂ) :
    (∫ x in D, g ⟪u,x⟫) = ∫ x in D, g (x 1) := by
  obtain ⟨e,he⟩ := Matheron.Contact.frame_of_normal u hu
  have mp : MeasurePreserving e.repr.toMeasurableEquiv := e.repr.measurePreserving
  rw [← integral_indicator measurableSet_closedBall,← integral_indicator measurableSet_closedBall]
  refine Eq.trans ?_ (mp.integral_comp' ((D).indicator (fun x : X => g (x 1))))
  apply integral_congr_ae
  filter_upwards with x
  change (D).indicator (fun y => g ⟪u,y⟫) x = (D).indicator (fun y => g (y 1)) (e.repr x)
  simp only [Set.indicator,Metric.mem_closedBall,dist_zero_right,e.repr.norm_map,e.repr_apply_apply,he]

theorem radial {u v : X} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (t : ℝ) :
    Fibre.laplace D (frequency u t) = Fibre.laplace D (frequency v t) := by
  let g (s : ℝ) := Complex.exp (Complex.I * (↑(π*t):ℂ) * (s:ℂ))
  exact (coord hu g).trans (coord hv g).symm

variable {S : Figure}

private theorem support (disk : (S : Set X) = D) {u : X} (hu : ‖u‖ = 1) :
    S.innerSupportFun u = 1 := by
  refine le_antisymm (innerSupportFun_le_iff.mpr ?_) ?_
  · intro x hx
    change x ∈ (S : Set X) at hx
    rw [disk,Metric.mem_closedBall,dist_zero_right] at hx
    exact (real_inner_le_norm x u).trans (by rwa [hu,mul_one])
  · have m : u ∈ (S : Set X) := by simp [disk,Metric.mem_closedBall,hu]
    simpa only [real_inner_self_eq_norm_sq,hu,one_pow] using (inner_le_innerSupportFun u m)

theorem constant_band (disk : (S : Set X) = D)
    (L : RadialLaw S) (br : ∀ n w, w ≠ 0 →
      BandRoot (fun t => Fibre.laplace (S : Set X) (frequency w t))
        (S.innerSupportFun w) n (L.r n w)) (n : ℕ)
    {u v : X} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : L.r n u = L.r n v := by
  have a := br n u (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero))
  have b := br n v (norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero))
  apply b.2.2.2
  · simpa only [support disk hu,support disk hv] using a.1
  · have z := a.2.1
    change (Fibre.laplace (S : Set X) (frequency u (L.r n u))).re = 0 at z
    change (Fibre.laplace (S : Set X) (frequency v (L.r n u))).re = 0
    rw [disk,radial hv hu,← disk]
    exact z

end Matheron.DoubleTilt.Disk
