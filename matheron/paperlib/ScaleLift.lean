import LiftFixed

/-! Transport a common homothety model back into the intersection of
the two direction spaces. Only the positive ends need countably many
multipliers, and a point at either end corresponds to r = 1. -/
open Set Filter Matheron.Boundary Matheron.Liu Matheron.Contact Matheron.Mean
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "Z" => (E₆ →L[ℝ] ℂ)
local notation "Coords" => ((X × X) × X)
local notation "Frame" => (E₆ ≃L[ℝ] (X × EuclideanSpace ℝ (Fin 4)))

local notation "Y" => EuclideanSpace ℝ (Fin 4)

variable {I J : Set (X × X)} {P Q : Set E₆} {p q : E₆} {π : E₆ →ₗ[ℝ] X}
    {A B : Frame} {φ : E₆ ≃L[ℝ] Coords}


def Family.plus (F : Family I) (s : ↥F.slopes) := F.index s s.property 1 one_ne_zero

def Family.ScaledCopies (F : Family I) (T : Set X) : Prop :=
  ∃ r : F.idx → ℝ, (∀ i, r i ∈ Ioc (0:ℝ) 1) ∧
    (∀ i, F.sets i = ((1-r i)/r i) • T) ∧ (range (r ∘ F.plus)).Countable

variable {W : Submodule ℝ E₆}

theorem liftFibre_image (A : Frame) (η : X →ₗ[ℝ] W)
    (hη : ∀ w, (η w : E₆) = φ.symm ((0,0),w)) (T : Set X) :
    liftFibre A φ '' T = inFibre A (η '' T) := by
  rw [inFibre,image_image]
  apply image_congr
  intro w _
  change (A (φ.symm ((0,0),w))).2 = (A (η w)).2
  rw [hη]

private theorem Family.lift_scales (F : Family (plot π (fibreMap φ) P p))
    (ma : ∀ z, (A z).1 = π z) (h : X → X × X)
    (base_eq : ∀ z ∈ P, (φ (z-p)).1 = h (π (z-p)))
    (η : X →ₗ[ℝ] W) (hη : ∀ w, (η w : E₆) = φ.symm ((0,0),w))
    {T : Set X} (copies : F.ScaledCopies T) : CountableScales P A (η '' T) := by
  obtain ⟨r,hr,sh,few⟩ := copies
  have atRay (s : ℝ) (hs : s ∈ F.slopes) (b : ℝ) (hb : b ≠ 0) :
      HasScale P A (η '' T) (b • ray s) (r (F.index s hs b hb)) := by
    refine ⟨hr _,?_⟩
    have c := F.lift_copy ma h base_eq s hs b hb
    rw [sh,liftFibre_image A η hη,image_smul_set] at c
    exact c
  have pos (s : ℝ) (hs : s ∈ F.slopes) :
      HasScale P A (η '' T) (ray s) ((r ∘ F.plus) ⟨s,hs⟩) := by
    simpa only [one_smul] using! atRay s hs 1 one_ne_zero
  refine ⟨?_,_,few,?_⟩
  · unfold HomotheticEnds
    filter_upwards [F.generic] with s hs
    have m := atRay s hs (-1) (by norm_num)
    rw [neg_one_smul] at m
    exact ⟨⟨_,pos s hs⟩,⟨_,m⟩⟩
  · intro avoid
    obtain ⟨s,hs,miss⟩ := (dense_of_mem_residual (inter_mem F.generic avoid)).nonempty
    exact miss ⟨_,mem_range_self (f := r ∘ F.plus) ⟨s,hs⟩,Or.inl (pos s hs)⟩

theorem local_of_scaled {σ : E₆ →ₗ[ℝ] X}
    (kq : IsCompact Q) (ma : ∀ z, (A z).1 = π z) (mb : ∀ z, (B z).1 = σ z)
    (ka : ∀ z, π z = 0 ↔ z ∈ directions Q) (kb : ∀ z, σ z = 0 ↔ z ∈ directions P)
    (ha hb : X → X × X) (ba : ∀ z ∈ P, (φ (z-p)).1 = ha (π (z-p)))
    (bb : ∀ z ∈ Q, (φ (z-q)).1 = hb (σ (z-q)))
    (into : ∀ w, φ.symm ((0,0),w) ∈ commonPlane Q P)
    {F : Family (plot π (fibreMap φ) P p)} {G : Family (plot σ (fibreMap φ) Q q)}
    (fixed : G.Fixed) (j : G.idx) (sizes : F.ScaledCopies (G.sets j)) : LocalScales P Q := by
  let ψ := φ.symm.toLinearEquiv.toLinearMap.comp (LinearMap.inr ℝ (X × X) X)
  let η := ψ.codRestrict (commonPlane Q P) into
  have hη (w : X) : (η w : E₆) = φ.symm ((0,0),w) := rfl
  have copies := G.lift_at fixed mb hb bb j
  rw [liftFibre_image B η hη] at copies
  exact ⟨B,A,_,fun z => by rw [mb]; exact kb z,fun z => by rw [ma]; exact ka z,
    copies.paired (kq.image B.continuous),F.lift_scales ma ha ba η hη sizes⟩

end Matheron.DoubleTilt
