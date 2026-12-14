import MeanTransfer

open Set Metric MeasureTheory Module ConvexBody
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.Mean
open Fibre.Modes
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {K L P Q : Set E₆}

namespace Sheets
variable (B : Sheets)

def mirror : Sheets where
  D := B.D
  k := B.k
  pos := B.pos
  g := fun x => -B.g x
  off := by
    intro x hx
    rw [B.off x hx]
    apply SetLike.coe_injective
    simp [coe_neg]
  graph := by
    have e : {p : Panel | p.1 ∈ B.D ∧ p.2 ∈ -B.g p.1} =
        (fun p : Panel => (p.1,-p.2)) '' B.panel := by
      ext ⟨x,w⟩
      constructor
      · intro h
        exact ⟨(x,-w),⟨h.1,h.2⟩,by simp⟩
      · rintro ⟨⟨a,u⟩,h,e⟩
        change (a,-u) = (x,w) at e
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact ⟨h.1,neg_mem_neg.mpr h.2⟩
    rw [e]
    exact B.graph.image (continuous_fst.prodMk continuous_snd.neg)

theorem mirror_defect (F : Figure) : defect B.mirror.mean F = -defect B.mean F := by
  apply mul_left_cancel₀ B.pos.ne'
  rw [mul_neg,← (B.defect_integral F).2]
  change volume.real B.mirror.D * defect B.mirror.mean F = _
  rw [← (B.mirror.defect_integral F).2]
  simp only [mirror,defect_neg,integral_neg]

theorem mirror_panel {c : Frame P Q} (b : B.panel = c.swap.flat '' Q) :
    B.mirror.panel = c.minus.swap.flat '' (-Q) := by
  ext ⟨x,w⟩
  have t : (x,w) ∈ B.mirror.panel ↔ (x,-w) ∈ B.panel := Iff.rfl
  rw [t,b]
  constructor
  · rintro ⟨u,hu,e⟩
    change (c.q u,c.z u) = (x,-w) at e
    obtain ⟨rfl,h⟩ := Prod.mk.inj e
    refine ⟨-u,neg_mem_neg.mpr hu,?_⟩
    change (-c.q (-u),c.z (-u)) = _
    simp [h]
  · rintro ⟨u,hu,e⟩
    change (-c.q u,c.z u) = (x,w) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨-u,hu,show (c.q (-u),c.z (-u)) = _ from by simp⟩

end Sheets

private theorem delta (A : Sheets) (T F : Figure) (s : ℝ) :
    volume.real (grow A.panel (T : Set Plane) + s • (({0} : Set Base) ×ˢ (F : Set Plane))) =
      volume.real A.D * area (A.mean + T + s • F) + A.offset := by
  rw [add_assoc A.mean,← A.volume_grow (T + s • F)]
  simp only [grow,coe_add,coe_smul,add_assoc,smul_set_prod,smul_set_singleton,smul_zero,
    prod_add_prod_comm,singleton_add_singleton,add_zero]

/-- A vertical test reads off the odd mixed area of the sum of the
two means. The reflected chart will supply their difference. -/
theorem Horizontal.defects {A : Sheets} {T : Figure}
    (h : Horizontal (grow A.panel (T : Set Plane))) (F : Figure) :
    defect A.mean F + defect T F = 0 := by
  let C := ({0} : Set Base) ×ˢ (F : Set Plane)
  have sym : -(Prod.fst '' C) = Prod.fst '' C := by
    rw [show Prod.fst '' C = {0} from fst_image_prod _ F.nonempty]
    simp
  have j := h C (isCompact_singleton.prod F.isCompact)
    ((convex_singleton _).prod F.convex) (singleton_nonempty _ |>.prod F.nonempty) sym
  have n : -C = ({0} : Set Base) ×ˢ ((-F : Figure) : Set Plane) := by
    simp [C,neg_prod,coe_neg]
  have e (s : ℝ) (hs : 0 ≤ s) :
      s * (2 * volume.real A.D * defect (A.mean+T) F) =
      volume.real (grow A.panel (T : Set Plane) + s • C) -
        volume.real (grow A.panel (T : Set Plane) + s • (-C)) := by
    rw [n]
    unfold C
    rw [delta,delta]
    linear_combination -volume.real A.D * area_delta (A.mean+T) F hs
  have d := j.congr (f₁ := fun s => s * (2 * volume.real A.D * defect (A.mean+T) F))
    e (e 0 le_rfl)
  have id := (hasDerivAt_id' (0 : ℝ)).hasDerivWithinAt (s := Ici 0)
  have eq := ((id.mul_const (2 * volume.real A.D * defect (A.mean+T) F)).derivWithin
    (uniqueDiffWithinAt_Ici _)).symm.trans (d.derivWithin (uniqueDiffWithinAt_Ici _))
  rw [one_mul,defect_add] at eq
  exact (mul_eq_zero.mp eq).resolve_left (mul_pos (by norm_num) A.pos).ne'

/-- The two conclusions are recorded for the same frame and summands. -/
structure MeanPair (A B : Sheets) : Prop where
  left : HasCentre (A.mean : Set Plane)
  right : HasCentre (B.mean : Set Plane)
  testLeft : Horizontal (grow A.panel (B.mean : Set Plane))
  testRight : Horizontal (grow B.panel (A.mean : Set Plane))
  evenLeft : ∀ F, defect A.mean F = 0
  evenRight : ∀ F, defect B.mean F = 0

theorem mean_pair (hK : Body K) (hL : Body L) (s : AmbiguousSplit K L P Q)
    (k : Balanced K P Q) (l : Balanced L P Q) (c : Frame P Q)
    {A B : Sheets} (a : A.panel = c.flat '' P) (b : B.panel = c.swap.flat '' Q) :
    MeanPair A B := by
  have px := c.transfer hK s.sum s.left.1 s.left.2.1 s.right.1 k b
  rw [← a] at px
  have ks : Balanced K Q P := by
    intro F h
    apply k F
    rwa [union_comm]
  have py := c.swap.transfer hK (s.sum.trans (add_comm _ _)) s.right.1 s.right.2.1 s.left.1 ks
    (B := A) a
  change Horizontal (grow (c.swap.flat '' Q) (A.mean : Set Plane)) at py
  rw [← b] at py
  have ll : Balanced L P (-Q) := by unfold Balanced; rw [dir_neg]; exact l
  have mx := c.minus.transfer hL (s.diff.trans (sub_eq_add_neg _ _))
    s.left.1 s.left.2.1 s.right.1.neg ll (B.mirror_panel (c := c) b)
  change Horizontal (grow (c.flat '' P) (B.mirror.mean : Set Plane)) at mx
  rw [← a] at mx
  have eq (F : Figure) : defect A.mean F = 0 ∧ defect B.mean F = 0 := by
    have plus := px.defects F
    have minus := mx.defects F
    rw [B.mirror_defect] at minus
    constructor <;> linarith
  exact ⟨centred _ (fun F => (eq F).1),centred _ (fun F => (eq F).2),px,py,
    fun F => (eq F).1,fun F => (eq F).2⟩

end Matheron.Mean
