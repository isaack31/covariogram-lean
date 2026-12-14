import LensDistance
import HorizontalModels

open Set Filter MeasureTheory
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

variable {D S : Set Base} {r : Base → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Reflection about o preserves both the closed base and its profile. -/
def CommonCentre (D : Set Base) (r : Base → ℝ) (o : Base) : Prop :=
  (∀ x, x ∈ D ↔ o+o-x ∈ D) ∧ ∀ x ∈ D, r (o+o-x) = r x

/-- Only one implication is needed here. A level set lies on a sphere
in a common linear coordinate system, centred at the image of o. -/
def SphericalLevels (D : Set Base) (r : Base → ℝ) (e : Base ≃L[ℝ] E) (o : Base) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, r x = r y → ‖e (x-o)‖ = ‖e (y-o)‖

theorem MomentEven.radial_base (h : MomentEven D r 1) (k : IsCompact D) (b : Convex ℝ D)
    (full : (interior D).Nonempty) (c : ContinuousOn r D)
    (e : Base ≃L[ℝ] E) (o : Base) (level : SphericalLevels D r e o) :
    ∀ x, x ∈ D ↔ o+o-x ∈ D := by
  let a := (Homeomorph.subRight o).trans e.toHomeomorph
  let A := a '' D
  have ka : IsCompact A := k.image a.continuous
  have ba : Convex ℝ A := by
    have eq : A = (fun x => -e o+x) '' (e '' D) := by
      rw [image_image]
      change (fun x => e (x-o)) '' D = _
      simp only [sub_eq_neg_add,map_add,map_neg]
    rw [eq]
    exact (b.linear_image e.toLinearEquiv.toLinearMap).translate _
  have fa : (interior A).Nonempty := by
    unfold A
    rw [← a.image_interior]
    exact full.image _
  have sym : -A = A := by
    apply symmetric_of_equal_chords ka ba fa
    rintro _ ⟨_,⟨u,hu,rfl⟩,_,⟨w,hw,rfl⟩,rfl⟩
    obtain ⟨x,hx,t⟩ := h.matching k b full c (show u-w ∈ D-D from ⟨u,hu,w,hw,rfl⟩)
    have m : a x - (a u - a w) = a (x-(u-w)) := by
      change e (x-o) - (e (u-o) - e (w-o)) = e (x-(u-w)-o)
      simp only [map_sub]
      abel
    refine ⟨a x,mem_image_of_mem a hx.1,?_,?_⟩
    · rw [m]
      exact mem_image_of_mem a hx.2
    · rw [m]
      exact level x hx.1 _ hx.2 t
  have flip (x) (hx : x ∈ D) : o+o-x ∈ D := by
    have mx : -a x ∈ A := sym ▸ neg_mem_neg.mpr (mem_image_of_mem a hx)
    have eq : -a x = a (o+o-x) := by
      change -e (x-o) = e (o+o-x-o)
      rw [← map_neg,show -(x-o) = o+o-x-o by abel]
    rw [eq] at mx
    obtain ⟨y,hy,ey⟩ := mx
    exact a.injective ey ▸ hy
  exact fun x => ⟨flip x,fun hx => sub_sub_cancel (o+o) x ▸ flip _ hx⟩

theorem PlanarCase.not_spherical (h : PlanarCase D r) (e : Base ≃L[ℝ] E) (o : Base) :
    ¬ SphericalLevels D r e o :=
  fun l => h.asymmetric ⟨o+o,h.parity.first.radial_base h.compact h.concave.1 h.full h.continuous e o l⟩

end Matheron.Fibre.Modes.Horizontal
