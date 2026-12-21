import SlabScaling

/-! Exact interval of depths and all chord sections of the slab
obtained by stretching a given projected body. -/
open Set MeasureTheory MeasureTheory.Measure Filter Matheron.Boundary
open scoped NNReal Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
open Tangential
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (E ≃L[ℝ] (X × Y))

namespace ChordFrame
variable {n : X} (F : ChordFrame n) (e : Frame) {s l : ℝ} (D : Set X)

def origin : E := e.symm (F.point D 0 0,0)

def change (ps : 0 < s) (pl : 0 < l) : E ≃ₜ Chart :=
  (Homeomorph.subRight (F.origin e D)).trans (F.linear e ps pl).toHomeomorph

def slab (ps : 0 < s) (pl : 0 < l) (K : Set E) (v : V) : SlabChart :=
  ⟨F.change e D ps pl '' K,
    (v.comp (F.linear e ps pl).symm.toContinuousLinearMap).toContinuousAffineMap⟩

theorem point_coord (r t : ℝ) :
    ⟪F.basis 0,F.point D r t⟫ = t ∧ ⟪n,F.point D r t⟫ = supportValue D 0 n-r :=
  Prod.mk.inj ((F.eq _).symm.trans (F.coord.apply_symm_apply _))

theorem normal (ps : 0 < s) (pl : 0 < l) (x : E) :
    (F.change e D ps pl x).1 = s * (supportValue D 0 n - ⟪n,(e x).1⟫) := by
  change (F.linear e ps pl (x-F.origin e D)).1 = _
  rw [F.linear_apply,map_sub,origin,e.apply_symm_apply]
  simp only [Prod.fst_sub,inner_sub_right,(F.point_coord D 0 0).2]
  ring

theorem exponent (ps : 0 < s) (pl : 0 < l) (K : Set E) (v : V) (x : E) :
    (F.slab e D ps pl K v).exponent (F.change e D ps pl x) = v (x-F.origin e D) := by
  change v ((F.linear e ps pl).symm (F.linear e ps pl (x-F.origin e D))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem member (ps : 0 < s) (pl : 0 < l) (K : Set E) (v : V) (r t : ℝ) (w : Y) :
    (s*r,packFive (t,w)) ∈ (F.slab e D ps pl K v).body ↔
      (F.point D r (l*t),w) ∈ e '' K := by
  let z := (F.point D r (l*t),w)
  have link : F.change e D ps pl (e.symm z) = (s*r,packFive (t,w)) := by
    change F.linear e ps pl (e.symm z-F.origin e D) = _
    rw [F.linear_apply,map_sub,origin,e.apply_symm_apply,e.apply_symm_apply]
    have h := F.point_coord D r (l*t)
    have h₀ := F.point_coord D 0 0
    simp only [z,Prod.fst_sub,Prod.snd_sub,inner_sub_right,h.2,h₀.2,h.1,h₀.1,
      sub_zero,inv_mul_cancel_left₀ pl.ne']
    congr 1
    ring
  change _ ∈ F.change e D ps pl '' K ↔ z ∈ e '' K
  rw [← link]
  constructor
  · rintro ⟨x,hx,eq⟩
    exact ⟨x,hx,by rw [(F.change e D ps pl).injective eq,e.apply_symm_apply]⟩
  rintro ⟨x,hx,eq⟩
  exact ⟨x,hx,by rw [← eq,e.symm_apply_apply]⟩

variable {K : Set E}
theorem chart_data (ps : 0 < s) (pl : 0 < l) (v : V) (hk : Body K) (hd : Body D)
    (proj : Prod.fst '' (e '' K) = D) :
    let S := (F.slab e D ps pl K v).body
    IsCompact S ∧ Convex ℝ S ∧ Prod.fst '' S = Icc 0 (s * normalWidth D n) := by
  let g := F.change e D ps pl
  have cv : Convex ℝ (g '' K) := by
    let o := F.origin e D
    have tr : Convex ℝ ((fun x => x-o) '' K) := by
      simpa only [sub_eq_add_neg,add_comm] using hk.convex.translate (-o)
    have im := tr.linear_image (F.linear e ps pl).toLinearEquiv.toLinearMap
    rw [image_image] at im
    exact im
  refine ⟨hk.compact.image g.continuous,cv,Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    have h := level_range hd (proj.le (mem_image_of_mem Prod.fst (mem_image_of_mem e hx))) n
    rw [F.normal]
    exact ⟨mul_nonneg ps.le h.1,mul_le_mul_of_nonneg_left h.2 ps.le⟩
  have level {y} (hy : y ∈ D) :
      s*(supportValue D 0 n-⟪n,y⟫) ∈ Prod.fst '' (g '' K) := by
    obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := proj.ge hy
    exact ⟨_,mem_image_of_mem g hx,F.normal e D ps pl x⟩
  obtain ⟨x,hx,ex,_⟩ := hd.max_support 0 n
  obtain ⟨y,hy,ey,_⟩ := hd.max_support 0 (-n)
  simp only [sub_zero,inner_neg_left] at ex ey
  have first := level hx
  have last := level hy
  rw [ex,sub_self,mul_zero] at first
  rw [show supportValue D 0 n-⟪n,y⟫ = normalWidth D n by unfold normalWidth; linarith] at last
  exact (cv.linear_image (LinearMap.fst ℝ ℝ Five)).ordConnected.out first last

end ChordFrame
end Matheron.Contact
