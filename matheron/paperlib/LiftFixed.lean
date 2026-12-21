import GridSampling
import MinimumFrontier

/-! A constant family in the common plane gives generic copies in the
original four-dimensional frame. In particular two constant families
are already excluded by the paired minimum criterion. -/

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

def Family.Fixed (F : Family I) := ∀ i k, F.shape i = F.shape k

def liftFibre (A : Frame) (φ : E₆ ≃L[ℝ] Coords) (w : X) : Y :=
  (A (φ.symm ((0,0),w))).2

/-- Only one section at a time is needed to lift a translated copy. -/
theorem Family.lift_copy (F : Family (plot π (fibreMap φ) P p))
    (ma : ∀ z, (A z).1 = π z) (h : X → X × X)
    (base_eq : ∀ z ∈ P, (φ (z-p)).1 = h (π (z-p)))
    (s : ℝ) (hs : s ∈ F.slopes) (b : ℝ) (hb : b ≠ 0) :
    StrictCopy (A '' P) (liftFibre A φ '' F.sets (F.index s hs b hb)) (b • ray s) := by
  let η := liftFibre A φ
  let i := F.index s hs b hb
  let x := F.point i
  have peak : strictPeak (plot π (fibreMap φ) P p) (b • ray s) x := F.peak s hs b hb
  have slice : sliceAt (plot π (fibreMap φ) P p) x = F.sets i + {F.shift i} := F.section_eq i
  let d := p + φ.symm (h x,F.shift i)
  have offset (z : E₆) (hz : z ∈ P) (e : π (z-p) = x)
      (w : X) (ew : fibreMap φ (z-p) = w + F.shift i) : z = φ.symm ((0,0),w) + d := by
    have hh : φ (z-p) = (h x,w + F.shift i) := Prod.ext (by rw [base_eq z hz,e]) ew
    have eq : z-p = φ.symm ((0,0),w) + φ.symm (h x,F.shift i) := by
      apply φ.injective
      rw [hh,map_add,φ.apply_symm_apply,φ.apply_symm_apply]
      exact Prod.ext (zero_add _).symm rfl
    unfold d
    rw [sub_eq_iff_eq_add.mp eq]
    abel
  have back (z : E₆) (e : π (z-p) = x) : (A z).1 = x + π p := by
    rw [ma,← e,map_sub,sub_add_cancel]
  refine ⟨x + π p,-(A d).2,?_,?_,?_⟩
  · obtain ⟨_,⟨z,hz,rfl⟩,e⟩ := peak.1
    exact ⟨_,⟨z,hz,rfl⟩,back z e⟩
  · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩ le
    apply back
    apply peak.2 _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    rw [ma,inner_add_right] at le
    change ⟪b • ray s,x⟫ ≤ ⟪b • ray s,π (z-p)⟫
    rw [map_sub,inner_sub_right]
    exact le_sub_iff_add_le.mpr le
  · ext t
    constructor
    · rintro ⟨z,hz,eq⟩
      have ex : π (z-p) = x := by rw [map_sub,← ma,eq]; exact add_sub_cancel_right _ _
      have mem : fibreMap φ (z-p) ∈ sliceAt (plot π (fibreMap φ) P p) x :=
        ⟨z,hz,Prod.ext ex rfl⟩
      rw [slice,add_singleton] at mem
      obtain ⟨w,hw,ew⟩ := mem
      have et := congrArg Prod.snd eq
      rw [offset z hz ex w ew.symm,map_add] at et
      refine ⟨η w,⟨w,hw,rfl⟩,?_⟩
      change η w - -(A d).2 = t
      rw [sub_neg_eq_add]
      exact et
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
      have mem : w + F.shift i ∈ sliceAt (plot π (fibreMap φ) P p) x := by
        rw [slice]
        exact ⟨w,hw,_,rfl,rfl⟩
      obtain ⟨z,hz,eq⟩ := mem
      have ex : π (z-p) = x := congrArg Prod.fst eq
      have ew : fibreMap φ (z-p) = w + F.shift i := congrArg Prod.snd eq
      refine ⟨z,hz,Prod.ext (back z ex) ?_⟩
      change (A z).2 = η w - -(A d).2
      rw [offset z hz ex w ew,map_add,sub_neg_eq_add]
      rfl

theorem Family.lift_at (F : Family (plot π (fibreMap φ) P p))
    (fixed : F.Fixed) (ma : ∀ z, (A z).1 = π z)
    (h : X → X × X) (base_eq : ∀ z ∈ P, (φ (z-p)).1 = h (π (z-p))) (j : F.idx) :
    GenericCopies (A '' P) (liftFibre A φ '' F.sets j) := by
  refine ⟨F.slopes,F.generic,?_⟩
  intro s hs b hb
  have eq : F.sets (F.index s hs b hb) = F.sets j := by
    unfold Family.sets
    rw [fixed _ j]
  rw [← eq]
  exact F.lift_copy ma h base_eq s hs b hb

/-- The four-dimensional fibre has two coordinates prescribed by the
base point. Translating the two free coordinates suffices. -/
theorem Family.lift_fixed (F : Family (plot π (fibreMap φ) P p))
    (fixed : F.Fixed) (ma : ∀ z, (A z).1 = π z)
    (h : X → X × X) (base_eq : ∀ z ∈ P, (φ (z-p)).1 = h (π (z-p))) :
    ∃ T : Set Y, GenericCopies (A '' P) T := by
  obtain ⟨r,hr⟩ := (dense_of_mem_residual F.generic).nonempty
  let j := F.index r hr 1 one_ne_zero
  exact ⟨_,F.lift_at fixed ma h base_eq j⟩

theorem paired_of_fixed (hp : p ∈ P) (hq : q ∈ Q) (kp : IsCompact P) (kq : IsCompact Q)
    (ma : ∀ z, (A z).1 = (φ z).1.1) (mb : ∀ z, (B z).1 = (φ z).1.2)
    (ka : ∀ z, (φ z).1.1 = 0 ↔ z ∈ directions Q) (kb : ∀ z, (φ z).1.2 = 0 ↔ z ∈ directions P)
    {F : Family (plot (rowMap φ) (fibreMap φ) P p)}
    {G : Family (plot (colMap φ) (fibreMap φ) Q q)}
    (a : F.Fixed) (b : G.Fixed) : PairedMinima P Q := by
  obtain ⟨S,hs⟩ := F.lift_fixed a ma (fun x => (x,0)) (fun z hz =>
    Prod.ext rfl ((kb _).mpr (Submodule.subset_span ⟨z,hz,p,hp,rfl⟩)))
  obtain ⟨T,ht⟩ := G.lift_fixed b mb (fun y => (0,y)) (fun z hz =>
    Prod.ext ((ka _).mpr (Submodule.subset_span ⟨z,hz,q,hq,rfl⟩)) rfl)
  exact ⟨B,A,T,S,fun z => by rw [mb]; exact kb z,fun z => by rw [ma]; exact ka z,
    ht.paired (kq.image B.continuous),hs.paired (kp.image A.continuous)⟩

end Matheron.DoubleTilt
