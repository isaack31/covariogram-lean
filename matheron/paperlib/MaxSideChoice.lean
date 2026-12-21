import PolygonSide
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.FinCases

/-! A pair of vertices on one supporting line maximizing the oriented
area of the triangle with third vertex at the origin. -/
open Set Module Matheron.Liu Matheron.FourRays
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.DoubleTilt.Turn.MaxSide

local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "P" => ℝ × ℝ
local notation "Form" => X →ₗ[ℝ] ℝ
variable {S V : Set X} {p q : X}


def area (p q : X) : ℝ := p 0 * q 1 - p 1 * q 0

def Common (S : Set X) (p q : X) : Prop :=
  ∃ L : Form, L p = 1 ∧ L q = 1 ∧ ∀ z ∈ S, L z ≤ 1

structure Choice (S V : Set X) (p q : X) : Prop where
  left : p ∈ V
  right : q ∈ V
  pos : 0 < area p q
  edge : Common S p q
  best : ∀ a ∈ V, ∀ b ∈ V, Common S a b → area a b ≤ area p q

theorem upper (hull : S = convexHull ℝ V) (L : Form) {b : ℝ}
    (h : ∀ z ∈ V, L z ≤ b) : ∀ z ∈ S, L z ≤ b := by
  have sub : V ⊆ {z | L z ≤ b} := fun z hz => h z hz
  rw [hull]
  exact fun _ hz => convexHull_min sub (convex_halfSpace_le L.isLinear b) hz

theorem opposite (sym : -S = S) {z : X} (hz : z ∈ S) : -z ∈ S := by
  rw [← sym]
  exact neg_mem_neg.mpr hz

private theorem positive (body : Body S) (sym : -S = S)
    (L : Form) {b : ℝ} (test : ∃ t, L t = 1) (bd : ∀ z ∈ S, L z ≤ b) :
    0 < b := by
  by_contra! h
  have sub : S ⊆ LinearMap.ker L := by
    intro z hz
    have low := bd _ (opposite sym hz)
    rw [map_neg] at low
    exact LinearMap.mem_ker.mpr (by linarith [bd z hz])
  have all : LinearMap.ker L = ⊤ :=
    Submodule.eq_top_of_nonempty_interior' L.ker (body.full.mono (interior_mono sub))
  obtain ⟨t,ht⟩ := test
  have e : L t = 0 := LinearMap.mem_ker.mp (by rw [all]; trivial)
  exact zero_ne_one (e.symm.trans ht)

theorem normalize (L : Form) {b : ℝ} (pos : 0 < b) (hp : L p = b) (hq : L q = b)
    (bd : ∀ z ∈ S, L z ≤ b) : Common S p q := by
  refine ⟨b⁻¹ • L,?_,?_,?_⟩
  · simp [hp,pos.ne']
  · simp [hq,pos.ne']
  intro z hz
  change b⁻¹ * L z ≤ 1
  simpa only [inv_mul_cancel₀ pos.ne'] using
    mul_le_mul_of_nonneg_left (bd z hz) (inv_nonneg.mpr pos.le)

/-- Pivot an upper support line at its rightmost contact until it reaches
a point of smaller height. The maximum is over a nonempty finite set. -/
theorem pivot (fin : V.Finite) (x y : X → ℝ)
    (height : ∀ z ∈ V, y z ≤ y p)
    (endpt : ∀ z ∈ V, y z = y p → x z ≤ x p)
    (below : ∃ z ∈ V, y z < y p) :
    ∃ q ∈ V, y q < y p ∧ ∃ m : ℝ,
      x q + m * y q = x p + m * y p ∧
      ∀ z ∈ V, x z + m * y z ≤ x p + m * y p := by
  let T := {z ∈ V | y z < y p}
  have nt : T.Nonempty := by
    obtain ⟨z,hz,h⟩ := below
    exact ⟨z,hz,h⟩
  let slope (z : X) := (x z - x p) / (y p - y z)
  obtain ⟨q,hq,maxi⟩ := T.exists_max_image slope (fin.subset fun _ h => h.1) nt
  refine ⟨q,hq.1,hq.2,slope q,?_,?_⟩
  · have eq : slope q * (y p - y q) = x q - x p :=
      div_mul_cancel₀ _ (sub_pos.mpr hq.2).ne'
    linarith
  intro z hz
  rcases (height z hz).eq_or_lt with he|hl
  · rw [he]
    exact add_le_add (endpt z hz he) le_rfl
  have bound := (div_le_iff₀ (sub_pos.mpr hl)).mp (maxi z ⟨hz,hl⟩)
  linarith

theorem lower_contact (hull : S = convexHull ℝ V) (sym : -S = S)
    (L : Form) (hp : p ∈ S) (pos : 0 < L p) : ∃ z ∈ V, L z < L p := by
  by_contra! h
  have le : ∀ z ∈ S, (-L) z ≤ -L p :=
    upper hull (-L) (fun z hz => neg_le_neg (h z hz))
  have b := le _ (opposite sym hp)
  simp only [LinearMap.neg_apply,map_neg,neg_neg] at b
  linarith

private theorem first_pair (body : Body S) (sym : -S = S)
    (fin : V.Finite) (hull : S = convexHull ℝ V) :
    ∃ p ∈ V, ∃ q ∈ V, Common S p q ∧ 0 < area p q := by
  let x : Form := (EuclideanSpace.proj (0 : Fin 2) : X →L[ℝ] ℝ).toLinearMap
  let y : Form := (EuclideanSpace.proj (1 : Fin 2) : X →L[ℝ] ℝ).toLinearMap
  have ne : V.Nonempty := by
    by_contra! empty
    have inside := body.full
    simp [hull,empty] at inside
  obtain ⟨a,ha,hi⟩ := V.exists_max_image y fin ne
  let T := {z ∈ V | y z = y a}
  obtain ⟨p,hp,last⟩ := T.exists_max_image x (fin.subset fun _ h => h.1) ⟨a,ha,rfl⟩
  have height (z : X) (hz : z ∈ V) : y z ≤ y p := (hi z hz).trans_eq hp.2.symm
  have yp : 0 < y p := by
    refine positive body sym y ?_ (upper hull y height)
    refine ⟨EuclideanSpace.single (1 : Fin 2) (1 : ℝ),?_⟩
    change (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 1
    simp
  have pin : p ∈ S := by rw [hull]; exact subset_convexHull ℝ _ hp.1
  obtain ⟨q,hq,lt,m,eq,bd⟩ := pivot fin x y height
    (fun z hz he => last z ⟨hz,he.trans hp.2⟩) (lower_contact hull sym y pin yp)
  let L : Form := x + m • y
  have cap : ∀ z ∈ S, L z ≤ L p := upper hull L bd
  have pos : 0 < L p := by
    refine positive body sym L ?_ cap
    refine ⟨EuclideanSpace.single (0 : Fin 2) (1 : ℝ),?_⟩
    let t : X := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    change t 0 + m * t 1 = 1
    simp [t]
  refine ⟨q,hq,p,hp.1,normalize L pos eq rfl cap,?_⟩
  have det : area q p = L p * (y p - y q) := by
    change x q * y p - y q * x p = (x p + m * y p) * (y p - y q)
    linear_combination y p * eq
  rw [det]
  exact mul_pos pos (sub_pos.mpr lt)

theorem choose (body : Body S) (sym : -S = S) (fin : V.Finite)
    (hull : S = convexHull ℝ V) : ∃ p q, Choice S V p q := by
  let A := {w ∈ V ×ˢ V | Common S w.1 w.2}
  obtain ⟨a,ha,b,hb,ab,pos⟩ := first_pair body sym fin hull
  have hab : (a,b) ∈ A := ⟨⟨ha,hb⟩,ab⟩
  have fa : A.Finite := (fin.prod fin).subset (fun _ hw => hw.1)
  obtain ⟨⟨p,q⟩,hpq,best⟩ := A.exists_max_image (fun w => area w.1 w.2) fa ⟨_,hab⟩
  exact ⟨p,q,hpq.1.1,hpq.1.2,pos.trans_le (best _ hab),hpq.2,
    fun x hx y hy h => best (x,y) ⟨⟨hx,hy⟩,h⟩⟩

end Matheron.DoubleTilt.Turn.MaxSide
