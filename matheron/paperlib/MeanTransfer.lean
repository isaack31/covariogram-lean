import MeanCoordinates
import SignVariation

open Set Metric MeasureTheory Module ConvexBody
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.Mean
open Fibre.Modes
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {K P Q : Set E₆}

/-- Odd first variations vanish for every compact convex test whose
projection to the horizontal plane is symmetric about zero. -/
def Horizontal (H : Set Panel) : Prop :=
  ∀ C : Set Panel, IsCompact C → Convex ℝ C → C.Nonempty →
    -(Prod.fst '' C) = Prod.fst '' C →
    HasDerivWithinAt (fun s : ℝ => volume.real (H + s • C) -
      volume.real (H + s • (-C))) 0 (Ici 0) 0

namespace Frame
variable (c : Frame P Q)

def lift : Panel →ₗ[ℝ] E₆ :=
  c.chart.symm.toLinearMap.comp
    ((((LinearMap.fst ℝ Base Plane).prod (0 : Panel →ₗ[ℝ] Base))).prod
      (LinearMap.snd ℝ Base Plane))

theorem lifted (u : Panel) : c.chart (c.lift u) = ((u.1,0),u.2) :=
  c.chart.apply_symm_apply _

theorem lift_mem (u : Panel) : c.lift u ∈ directions P := by
  rw [← c.kq,LinearMap.mem_ker]
  exact congrArg (fun w : Space => w.1.2) (c.lifted u)

theorem project_lift (u : Panel) : c.p (c.lift u) = u.1 :=
  congrArg (fun w : Space => w.1.1) (c.lifted u)

theorem flat_lift (u : Panel) : c.flat (c.lift u) = u :=
  congrArg (fun w : Space => (w.1.1,w.2)) (c.lifted u)

private theorem test_even {C : Set Panel} {F : ConvexBody E₆}
    (lifted : (F : Set E₆) = c.lift '' C) (sym : -(Prod.fst '' C) = Prod.fst '' C)
    (u : E₆) (hu : u ∈ ((directions P)ᗮ : Set E₆) ∪ ((directions Q)ᗮ : Set E₆)) :
    F.innerSupportFun u = F.innerSupportFun (-u) := by
  have pair (x : E₆) (hx : x ∈ F) : ∃ y ∈ F, ⟪x,u⟫ = ⟪y,-u⟫ := by
    change x ∈ (F : Set E₆) at hx
    rw [lifted] at hx
    obtain ⟨a,ha,rfl⟩ := hx
    have mem : -a.1 ∈ Prod.fst '' C := sym ▸ neg_mem_neg.mpr (show a.1 ∈ Prod.fst '' C from ⟨a,ha,rfl⟩)
    obtain ⟨b,hb,e⟩ := mem
    refine ⟨c.lift b,show c.lift b ∈ (F : Set E₆) from lifted.symm ▸ mem_image_of_mem _ hb,?_⟩
    have z : ⟪u,c.lift a+c.lift b⟫ = 0 := by
      rcases hu with hp|hq
      · exact ((directions P).mem_orthogonal' u).mp hp _
          ((directions P).add_mem (c.lift_mem a) (c.lift_mem b))
      · apply ((directions Q).mem_orthogonal' u).mp hq
        rw [← c.kp,LinearMap.mem_ker,map_add,c.project_lift,c.project_lift,e,add_neg_cancel]
    rw [real_inner_comm,inner_add_left] at z
    rw [inner_neg_right]
    exact eq_neg_of_add_eq_zero_left z
  apply le_antisymm
  · apply innerSupportFun_le_iff.mpr
    intro x hx
    obtain ⟨y,hy,e⟩ := pair x hx
    exact e.trans_le (inner_le_innerSupportFun _ hy)
  · apply innerSupportFun_le_iff.mpr
    intro x hx
    obtain ⟨y,hy,e⟩ := pair x hx
    rw [inner_neg_right] at e
    rw [inner_neg_right,e,neg_neg]
    exact inner_le_innerSupportFun _ hy

theorem transfer (hK : Body K) (sum : K = P+Q)
    (k : IsCompact P) (v : Convex ℝ P) (l : IsCompact Q) (bal : Balanced K P Q)
    {B : Sheets} (b : B.panel = c.swap.flat '' Q) :
    Horizontal (grow (c.flat '' P) (B.mean : Set Plane)) := by
  intro C kc vc nc sym
  obtain ⟨d,pos,h⟩ := c.compress hK sum k v l b
  let F : ConvexBody E₆ :=
    ⟨c.lift '' C,vc.linear_image _,kc.image c.lift.continuous_of_finiteDimensional,nc.image _⟩
  have j := (bal F (c.test_even rfl sym)).div_const (d * volume.real B.D)
  rw [zero_div] at j
  let H := grow (c.flat '' P) (B.mean : Set Plane)
  have f {T : Set Panel} (kt : IsCompact T) (vt : Convex ℝ T) :
      volume.real (K + c.lift '' T) =
        d * (volume.real B.D * volume.real (H + T) +
          volume.real (c.p '' P + Prod.fst '' T) * B.offset) := by
    have inc : c.lift '' T ⊆ directions P := by
      rintro _ ⟨u,_,rfl⟩
      exact c.lift_mem u
    rw [h (kt.image c.lift.continuous_of_finiteDimensional) (vt.linear_image _) inc,
      image_add,image_add,image_image,image_image]
    simp only [c.flat_lift,c.project_lift,image_id',H,grow]
    rw [add_right_comm (c.flat '' P) T]
  have e (s : ℝ) :
      volume.real (H + s • C) - volume.real (H + s • (-C)) =
      (volume.real (K + s • (F : Set E₆)) - volume.real (K + s • (-(F : Set E₆)))) /
        (d * volume.real B.D) := by
    have pr : Prod.fst '' (s • (-C)) = Prod.fst '' (s • C) := by
      change (LinearMap.fst ℝ Base Plane) '' (s • (-C)) =
        (LinearMap.fst ℝ Base Plane) '' (s • C)
      rw [image_smul_comm _ _ _ (map_smul _ _),image_smul_comm _ _ _ (map_smul _ _),image_neg]
      exact congrArg (s • ·) sym
    have g (T : Set Panel) : c.lift '' (s • T) = s • (c.lift '' T) :=
      image_smul_comm _ _ _ (map_smul _ _)
    rw [show (F : Set E₆) = c.lift '' C from rfl,← image_neg,← g,← g,
      f (kc.smul s) (vc.smul s),f (kc.neg.smul s) (vc.neg.smul s),pr]
    apply (eq_div_iff (mul_pos pos B.pos).ne').mpr
    ring
  exact j.congr (fun s _ => e s) (e 0)

end Frame
end Matheron.Mean
