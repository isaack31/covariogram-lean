import SquareFamily

open Set Module
open scoped Pointwise
noncomputable section
namespace Matheron.Fibre.Modes
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {P Q : Set E₆} {p q z : E₆ →ₗ[ℝ] Base} {e : E₆ ≃ₗ[ℝ] Chart}
    {a b : Base}

private theorem box_add {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    box r + box s = box (r+s) := by
  unfold box
  rw [prod_add_prod_comm,Icc_add_Icc (by linarith) (by linarith),neg_add]

theorem fibre_add (he : ∀ u, e u = ((p u,q u),z u))
    (gp : ∀ u ∈ P, q u = a) (fq : ∀ v ∈ Q, p v = b) (x y : Base) :
    fibre ((fun u => e u - ((b,a),0)) '' (P+Q)) (x,y) =
      planeSection P p z x + planeSection Q q z y := by
  have add (u) (hu : u ∈ P) (v) (hv : v ∈ Q) :
      e (u+v) - ((b,a),0) = ((p u,q v),z u+z v) := by
    rw [he]
    simp [map_add,fq _ hv,gp _ hu]
  ext w
  constructor
  · rintro ⟨_,⟨u,hu,v,hv,rfl⟩,h⟩
    change e (u+v) - ((b,a),0) = ((x,y),w) at h
    rw [add _ hu _ hv,Prod.mk.injEq,Prod.mk.injEq] at h
    exact ⟨_,⟨u,⟨hu,h.1.1⟩,rfl⟩,_,⟨v,⟨hv,h.1.2⟩,rfl⟩,h.2⟩
  · rintro ⟨_,⟨u,⟨hu,rfl⟩,rfl⟩,_,⟨v,⟨hv,rfl⟩,rfl⟩,rfl⟩
    exact ⟨_,⟨u,hu,v,hv,rfl⟩,add _ hu _ hv⟩

theorem Family.tiles (F : Family P p z) (G : Family Q q z)
    (he : ∀ u, e u = ((p u,q u),z u))
    (gp : ∀ u ∈ P, q u = a) (fq : ∀ v ∈ Q, p v = b) :
    Tiles F.data G.data (F.M+G.M) ((fun u => e u - ((b,a),0)) '' (P+Q)) := by
  intro x y
  rw [fibre_add he gp fq]
  by_cases h : (x,y) ∈ F.data.D ×ˢ G.data.D
  · obtain ⟨d,hd,j⟩ := F.sections _ h.1
    obtain ⟨c,hc,l⟩ := G.sections _ h.2
    refine ⟨d+c,(map_add height _ _).trans (congrArg₂ (· + ·) hd hc),?_⟩
    simp only [h,ite_true,j,l]
    rw [show ({d} + (F.M + box (F.data.r x))) + ({c} + (G.M + box (G.data.r y))) =
      ({d}+{c}) + (F.M+G.M + (box (F.data.r x) + box (G.data.r y))) by ac_rfl,
      box_add (F.data.pos _ h.1) (G.data.pos _ h.2),singleton_add_singleton,singleton_add]
    simp only [sub_neg_eq_add,add_comm _ (d+c)]
  · refine ⟨(F.data.c x,G.data.c y),rfl,?_⟩
    simp only [h,ite_false]
    apply eq_empty_of_forall_notMem
    rintro w ⟨_,⟨u,⟨hu,rfl⟩,_⟩,_,⟨v,⟨hv,rfl⟩,_⟩,_⟩
    exact h ⟨F.base ▸ mem_image_of_mem p hu,G.base ▸ mem_image_of_mem q hv⟩

def Family.squareData (F : Family P p z) (G : Family Q q z)
    (he : ∀ u, e u = ((p u,q u),z u)) (gp : ∀ u ∈ P, q u = a) (fq : ∀ v ∈ Q, p v = b) :
    SquareData ((fun u => e u - ((b,a),0)) '' (P+Q)) ((fun u => e u - ((-b,a),0)) '' (P-Q))
      ((p.prod (height.comp z)) '' P) ((q.prod (height.comp z)) '' Q) where
  P := F.data
  Q := G.data
  C := F.M+G.M
  k := F.k.add G.k
  v := F.v.add G.v
  n := F.n.add G.n
  sym := by rw [neg_add,F.sym,G.sym]
  first := F.intervals
  second := G.intervals
  sum := F.tiles G he gp fq
  diff := by
    rw [sub_eq_add_neg]
    apply F.tiles G.neg he gp
    intro v hv
    have r := fq (-v) hv
    rw [map_neg] at r
    simpa using congrArg Neg.neg r

end Matheron.Fibre.Modes
