import TrackedGrid

/-! A single pair of rows on a complex line works for all real
multiples, including both signs. The height is that of the plotted
slice, hence includes exactly its translation in this chart. -/
open Set Filter Matheron.Boundary Matheron.Liu Matheron.Contact Matheron.Mean
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Coords" => ((X × X) × X)
variable {φ : E ≃L[ℝ] Coords} {P Q K : Set E} {x p q : E} {π : E →ₗ[ℝ] X}

theorem plot_height (ker : LinearMap.ker π = directions Q) (w : X) :
    sectionHeight P Q x p (vertical φ w) =
      supportValue (sliceAt (plot π (fibreMap φ) P p) (π (x-p))) 0 w := by
  unfold sectionHeight supportValue
  congr 1
  have eq (z : E) : ⟪vertical φ w,z-p⟫ = ⟪w,fibreMap φ (z-p)-0⟫ := by
    rw [sub_zero,vertical,ContinuousLinearMap.adjoint_inner_left]
    rfl
  have loc (z : E) : z-x ∈ directions Q ↔ π (z-p) = π (x-p) := by
    rw [← ker,LinearMap.mem_ker,← sub_eq_zero (a := π (z-p)),← map_sub,sub_sub_sub_cancel_right]
  ext r
  constructor
  · rintro ⟨z,⟨hz,mem⟩,rfl⟩
    exact ⟨_,⟨z,hz,Prod.ext ((loc z).mp mem) rfl⟩,(eq z).symm⟩
  · rintro ⟨y,⟨z,hz,e⟩,rfl⟩
    refine ⟨z,⟨hz,(loc z).mpr (congrArg Prod.fst e)⟩,?_⟩
    have h : fibreMap φ (z-p) = y := congrArg Prod.snd e
    dsimp only
    rw [eq,h]

theorem scale_row {f g Z : V → ℂ} {i j : V} {d l : ℕ} {R : ℂ → Polynomial ℂ} {w : X}
    (row : TiltRow K f g p q i j d l (axis (vertical φ w)) Z R) (c : ℝ) :
    TiltRow K f g p q i j d l (axis (vertical φ (c • w))) Z (fun z => R (z*c)) := by
  have eq (z : ℂ) : z • axis (vertical φ (c • w)) = (z*c) • axis (vertical φ w) := by
    rw [map_smul (vertical φ),← axis_scale,smul_smul]
  refine ⟨fun _ => row.degree _,fun n => (row.analytic n).comp (differentiable_id.mul_const _),
    fun u z => ?_,fun u z => ?_⟩
  · simp only [eq]
    exact row.limit u (z*c)
  · simp only [eq]
    exact row.product u (z*c)

theorem row_axis {a : BaseContact K} (ma : ∀ z, (a.frame z).1 = rowMap φ z) :
    a.axis = axis (first φ a.dir) := by
  ext1 z
  change (⟪a.dir,(a.frame z).1⟫:ℂ) = (⟪first φ a.dir,z⟫:ℂ)
  rw [ma,first,ContinuousLinearMap.adjoint_inner_left]
  rfl

theorem col_axis {b : BaseContact K} (mb : ∀ z, (b.frame z).1 = colMap φ z) :
    b.axis = axis (second φ b.dir) := by
  ext1 z
  change (⟪b.dir,(b.frame z).1⟫:ℂ) = (⟪second φ b.dir,z⟫:ℂ)
  rw [mb,second,ContinuousLinearMap.adjoint_inner_left]
  rfl

end Matheron.DoubleTilt
