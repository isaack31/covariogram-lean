import GenericVolume
import FibreChart

/-! Generic limits on the actual four-dimensional fibres of a
Minkowski sum. The slope is chosen before the complex test. -/
open Set MeasureTheory Filter Matheron.Contact Matheron.Liu
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (E ≃L[ℝ] (X × Y))
variable {K P Q : Set E} (e : Frame)

theorem frame_body (hK : Body K) : Body (Prod.fst '' (e '' K)) := by
  have cv : Convex ℝ (e '' K) := hK.convex.linear_image e.toLinearEquiv.toLinearMap
  refine ⟨cv.linear_image (LinearMap.fst ℝ X Y),
    (hK.compact.image e.continuous).image continuous_fst,?_⟩
  exact ((hK.full.image e).mono (e.isOpenMap.image_interior_subset K) |>.image Prod.fst).mono
    (isOpenMap_fst.image_interior_subset _)

theorem generic_fibre (hK : Body K) (sum : K = P+Q)
    (proj : ∀ z : E, (e z).1 = 0 ↔ z ∈ directions P) :
    ∀ᶠ r in residual ℝ, ∀ b : ℝ, b ≠ 0 →
      let m := b • (unit2 0 + r • unit2 1)
      ∃ p₀ ∈ P, ∃ q₀ ∈ Q, let x := (e (p₀+q₀)).1
        (∀ y ∈ Prod.fst '' (e '' K), ⟪m,y⟫ = (frame_body e hK).support 0 m → y = x) ∧
        0 < fibreVolume (e '' K) x ∧
        ∀ u : V, Tendsto (fun t => shiftedTilt K (baseAxis e m) t u) atTop
          (𝓝 (fibreIntegral (e '' K) (fibreWeight e u) x / (fibreVolume (e '' K) x : ℂ))) := by
  have cv : Convex ℝ (e '' K) := hK.convex.linear_image e.toLinearEquiv.toLinearMap
  filter_upwards [generic_section_mean (hK.compact.image e.continuous) cv (frame_body e hK)]
    with r hr b nb m
  obtain ⟨x,⟨_,⟨z,hz,rfl⟩,rfl⟩,face,avg⟩ := hr b nb
  rw [sum] at hz
  obtain ⟨p₀,hp,q₀,hq,rfl⟩ := hz
  have pos := sum_fibre_pos hK sum proj hp hq rfl
  exact ⟨p₀,hp,q₀,hq,face,pos,shifted_fibre_limit e hK (frame_body e hK) m _ face pos avg⟩

end Matheron.Boundary
