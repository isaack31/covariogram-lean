import SupportTransfer
import SupportAxis
import SupportGrid
import SupportGain

/-! The direction is chosen before the common zero and before the
increment. Reflections, translations and changes of frame are allowed. -/
open Set MeasureTheory Matheron.DoubleTilt Matheron.Liu Matheron.FourRays Matheron.Boundary
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.Profile
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "P" => ℝ × ℝ
variable {S : Set X}

private theorem centre_mem {C : Set P} (k : Width C 1) (sym : -C = C)
    (n : (interior C).Nonempty) : (0:P) ∈ interior C := by
  obtain ⟨x,hx⟩ := n
  have neg : -x ∈ interior C := by
    have sub : -interior C ⊆ C := by
      intro y hy
      rw [← sym]
      change -y ∈ C
      exact interior_subset (show -y ∈ interior C from hy)
    exact interior_maximal sub isOpen_interior.neg (neg_mem_neg.mpr hx)
  simpa only [midpoint_neg_self] using k.convex.interior.midpoint_mem neg hx

theorem plane_test (body : Body S) (sym : -S = S) (bad : ¬ FourHull S) : PlaneTest S := by
  obtain ⟨e,u,first,unit,k,escape⟩ := generic_frame body sym bad
  have opp : -(e '' S) = e '' S := by rw [← image_neg e,sym]
  have o := centre_mem k opp ((body.full.image e).mono (e.isOpenMap.image_interior_subset _))
  intro W j v
  let E := j.symm.trans e
  let ξ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp E.toContinuousLinearMap
  let T := Boundary.shifted (j '' S) v
  have kt : IsCompact T := shifted_compact (body.compact.image j.continuous) v
  have chart : (fun y => E (y+v)) '' T = e '' S := by
    unfold T Boundary.shifted
    rw [image_image,image_image]
    simp only [sub_add_cancel,E,ContinuousLinearEquiv.trans_apply,j.symm_apply_apply]
  have pick (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : ∃ a ∈ T, ξ a + ξ v = x := by
    rw [← k.image,← chart] at hx
    obtain ⟨_,⟨a,ha,rfl⟩,eq⟩ := hx
    exact ⟨a,ha,by rw [← map_add]; exact eq⟩
  obtain ⟨p,hp,ep⟩ := pick 1 (by simp)
  obtain ⟨q,hq,eq⟩ := pick 0 (by simp)
  refine ⟨ξ,⟨p,hp,q,hq,by linarith only [ep,eq]⟩,?_⟩
  intro z zero
  have lap := image_zero E v kt chart (z := z) zero
  obtain ⟨r,pr,mz,cos⟩ := real_frequency body sym e u first unit lap
  obtain ⟨c,pc,η,pe,low⟩ := k.gain opp pr mz (escape r pr)
  let L := phase r z (E v).1
  have form (x : W) : L (Complex.exp (z * ξ x)) = Real.sin r * Real.cos (r*(E (x+v)).1) :=
    phase_value cos E v x
  refine ⟨L,?_⟩
  simp_rw [form]
  refine gain_of_profile E v kt chart k o _ (uniform_test r) ?_ pc pe ?_
  · intro s
    simp_rw [← form]
    exact phase_zero E kt L (z := z) zero s
  intro U δ h tiny
  rw [integral_const_mul]
  exact low U h tiny

end Matheron.Profile
