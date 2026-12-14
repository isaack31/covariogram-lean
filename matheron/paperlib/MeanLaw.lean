import MeanThick
import OddMeasure

open Set Metric MeasureTheory Module
open scoped Pointwise
noncomputable section
namespace Matheron.Mean
open Fibre.Modes
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {K L P Q : Set E₆}

private theorem wall {A B : Sheets} (v : Convex ℝ A.panel)
    (h : Horizontal (grow A.panel (B.mean : Set Plane))) :
    OddOnWall (grow A.panel (B.mean : Set Plane)) := by
  have n : A.panel.Nonempty := by
    have d : A.D.Nonempty := Set.nonempty_iff_ne_empty.mpr fun e =>
      A.pos.ne' (by simp [e])
    obtain ⟨x,hx⟩ := d
    obtain ⟨y,hy⟩ := (A.g x).nonempty
    exact ⟨(x,y),hx,hy⟩
  apply h.onWall (grow_compact (J := A.panel) A.graph B.mean.isCompact)
    (v.add ((convex_singleton _).prod B.mean.convex))
  exact n.add ((singleton_nonempty _).prod B.mean.nonempty)

/-- In every adapted frame the mean fibres are centrally symmetric
and the odd surface measures vanish off the horizontal normals. -/
def MeanLaw (P Q : Set E₆) : Prop :=
  ∀ c : Frame P Q, ∃ A B : Sheets, A.panel = c.flat '' P ∧ B.panel = c.swap.flat '' Q ∧
    HasCentre (A.mean : Set Plane) ∧ HasCentre (B.mean : Set Plane) ∧
    OddOnWall (grow A.panel (B.mean : Set Plane)) ∧ OddOnWall (grow B.panel (A.mean : Set Plane))

theorem mean_fibres (hK : Body K) (hL : Body L) (a : AmbiguousSplit K L P Q)
    (k : Balanced K P Q) (l : Balanced L P Q) : MeanLaw P Q := by
  intro c
  obtain ⟨A,u⟩ := c.sheets hK a.sum a.left.1 a.left.2.1
  obtain ⟨B,v⟩ := c.swap.sheets hK (a.sum.trans (add_comm _ _)) a.right.1 a.right.2.1
  have pair := mean_pair hK hL a k l c u v
  exact ⟨A,B,u,v,pair.left,pair.right,
    wall (by rw [u]; exact a.left.2.1.linear_image _) pair.testLeft,
    wall (by rw [v]; exact a.right.2.1.linear_image _) pair.testRight⟩

/-- Selection with no assumption that the pair fails classification. -/
theorem selected_means (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (bad : ¬ Equivalent K L) :
    ∃ P Q, AmbiguousSplit K L P Q ∧
      ¬ HasCentre ((directions Q).mkQ '' K) ∧ ¬ HasCentre ((directions P).mkQ '' K) ∧
      Balanced K P Q ∧ Balanced L P Q ∧ MeanLaw P Q := by
  obtain ⟨P,Q,a,x,y,k,l⟩ := balanced_split hK hL eq bad
  exact ⟨P,Q,a,x,y,k,l,mean_fibres hK hL a k l⟩

/-- A hypothetical six-dimensional exception admits an adapted frame,
obeys the mean law in every such frame, and cannot have both families
of thickened parallelograms in any common coordinates. -/
theorem mean_frontier (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (bad : ¬ Equivalent K L) (fail : ¬ ProductPair K L) :
    ∃ P Q, PlaneOverlap K L P Q ∧ Nonempty (Frame P Q) ∧ MeanLaw P Q ∧
      ∀ p q z : E₆ →ₗ[ℝ] Base, LinearMap.ker p = directions Q →
        LinearMap.ker q = directions P →
        Function.Injective (z.comp (directions P ⊓ directions Q : Submodule ℝ E₆).subtype) →
        ∀ (M N : Set Base) (r s : Base → ℝ), ¬ (Thick P p z M r ∧ Thick Q q z N s) := by
  obtain ⟨P,Q,h,k,l⟩ := balanced_frontier hK hL eq bad fail
  refine ⟨P,Q,h,Frame.exists_frame h,mean_fibres hK hL h.1 k l,?_⟩
  obtain ⟨a,dp,dq,_,ap,aq,_⟩ := h
  rintro p q z kp kq iz M N r s ⟨F,G⟩
  exact fail (product_of_thick hK hL eq bad a dp dq ap aq k l kp kq iz F G).2.2.2

end Matheron.Mean
