import NormalSector
import ScaledTest
import MinimumContacts
import CapShifts

/-! Translate the two bodies in opposite directions. The original
zero sequence still belongs to one factor. The projected bodies now
agree in the same frame and no translation of the angular chart is needed. -/
open Set MeasureTheory Filter Metric Matheron.Surface Matheron.Boundary Matheron.Liu
open scoped ENNReal Pointwise Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact.Facet
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Axes" => OrthonormalBasis (Fin 2) ℝ X
local notation "Frame" => (E ≃L[ℝ] (X × Y))
variable {K L P Q : Set E} {D : Set X} {hD : Body D} {n : X} {e : Frame} {b : C(E,ℝ)}

def move (K : Set E) (q : E) := (fun x => x-q) '' K

theorem moved_body (hK : Body K) (q : E) : Body (move K q) := by
  have eq : move K q = K + {-q} := by rw [add_singleton]; simp only [move,sub_eq_add_neg]
  rw [eq]
  exact SignedCaps.shifted hK _

theorem moved_zeros (hK : Body K) (hL : Body L) {z : ℕ → V}
    (zero : FactoredZeros K L z) (q : E) : FactoredZeros (move K q) (move L (-q)) z := by
  obtain ⟨f,g,F,zero⟩ := zero
  refine ⟨f,recentered g q,⟨F.analyticA,analytic_recentered F.analyticB q,F.typeA,
    F.typeB.recenter q,F.hermitianA,?_,F.unit,?_,?_⟩,fun j => by simp [recentered,zero]⟩
  · intro w
    rw [recentered,recentered,F.hermitianB,bar_apply,map_mul,← Complex.exp_conj,map_neg]
  · intro w
    change Fibre.laplace _ _ = _
    rw [move,Fibre.translate_laplace hK.compact]
    change _ * exponentialTransform K w = _
    rw [F.left,recentered]
    ring
  intro w
  change Fibre.laplace _ _ = _
  rw [move,Fibre.translate_laplace hL.compact]
  change _ * exponentialTransform L w = _
  rw [F.right,recentered,map_neg,_root_.neg_apply]
  ring

theorem moved_projection (sum : K = P+Q) (diff : L = P-Q)
    (ker : ∀ x, (e x).1 = 0 ↔ x ∈ directions Q) {q : E} (hq : q ∈ Q) :
    Prod.fst '' (e '' move K q) = (fun x => (e x).1) '' P ∧
    Prod.fst '' (e '' move L (-q)) = (fun x => (e x).1) '' P := by
  have same (y : E) (hy : y ∈ Q) : (e y).1 = (e q).1 := by
    have hz := (ker (y-q)).mpr (Submodule.subset_span
      (show y-q ∈ Q-Q from ⟨y,hy,q,hq,rfl⟩))
    rwa [map_sub,Prod.fst_sub,sub_eq_zero] at hz
  rw [sum,diff]
  constructor
  · ext z
    constructor
    · rintro ⟨_,⟨_,⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩,rfl⟩,rfl⟩
      exact ⟨x,hx,by simp [same y hy]⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨_,⟨_,⟨_,⟨x,hx,q,hq,rfl⟩,rfl⟩,rfl⟩,by simp⟩
  ext z
  constructor
  · rintro ⟨_,⟨_,⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    exact ⟨x,hx,by simp [same y hy]⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨_,⟨_,⟨_,⟨x,hx,q,hq,rfl⟩,rfl⟩,rfl⟩,by simp⟩

theorem unshift_test (hK : Body K) (hL : Body L) {q : E}
    (test : FixedAt (move K q) (move L (-q)) b (fun _ => 0)) : DirectionTest K L b := by
  apply FixedAt.direction
  obtain ⟨l,r,hl,hr,span,D,m,a,o,p,bor,μ,fin,G,A,R,S,ha,hR,sub,pos,check⟩ := test
  refine ⟨l,r,hl,hr,span,D,m,a,o,p,bor,μ,fin,G,A,R,S,ha,hR,sub,pos,?_⟩
  intro y hy s t w δ z ht hw band sector zeros
  have zero := moved_zeros hK hL zeros q
  have prof := check y hy s t w δ ht hw band sector zero
  obtain ⟨f,g,F,vanish⟩ := zero
  exact (prof.excludes (moved_body hK _) (moved_body hL _) F vanish).elim

end Matheron.Contact.Facet
