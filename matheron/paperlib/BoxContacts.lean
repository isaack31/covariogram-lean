import BoxExclusion
import FourPairReduction
import ThickInterior

/-! The two segment tests use the same chart, the same opposite
normals and the same underlying sections of the fixed summand. -/
open Set MeasureTheory Module Filter Matheron.Boundary Matheron.Liu Matheron.Contact
open scoped Pointwise Topology
noncomputable section
namespace Matheron.DoubleTilt.Rectangles
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "Coords" => ((X × X) × X)
local notation "Frame" => (E ≃L[ℝ] (X × EuclideanSpace ℝ (Fin 4)))
local notation "PlaneFrame" => (X ≃L[ℝ] (ℝ × ℝ))
variable {K L P Q : Set E} {p q : E} {π ρ : E →ₗ[ℝ] X}
    {A B : Frame} {φ : E ≃L[ℝ] Coords}

private theorem thick_vertical {W : Submodule ℝ E} (P : Set E) (π : E →ₗ[ℝ] X)
    (σ : E →ₗ[ℝ] W) (C : Set W) :
    verticalSum (thickChart P π σ 0) C = thickChart P π σ C := by
  ext z
  constructor
  · rintro ⟨_,⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩,_,⟨c,hc,rfl⟩,rfl⟩
    refine ⟨(x,c),⟨hx,hc⟩,?_⟩
    change (π x,σ x+c) = (π x,σ x+t) + (0,c)
    rw [show t = 0 from ht]
    exact Prod.ext (add_zero _).symm (by simp)
  rintro ⟨⟨x,c⟩,⟨hx,hc⟩,rfl⟩
  refine ⟨_,⟨(x,0),⟨hx,rfl⟩,rfl⟩,_,⟨c,hc,rfl⟩,?_⟩
  change (π x,σ x+0) + (0,c) = (π x,σ x+c)
  exact Prod.ext (add_zero _) (by simp)

/-- At a moving contact, retain the actual translate of its model.
The minimum and the two tilt directions are fixed before this contact. -/
private theorem tests_at (hK : Body K) (sum : K = P+Q)
    (kp : IsCompact P) (vp : Convex ℝ P) (kq : IsCompact Q) (vq : Convex ℝ Q)
    (dq : finrank ℝ (directions Q) = 4) (dim : finrank ℝ (commonPlane P Q) = 2)
    {σ : E →ₗ[ℝ] ↥(commonPlane P Q)} (ret : ∀ z : commonPlane P Q, σ z = z)
    (areas : ContactAreas K P Q) (no : ¬ Splits (K-K)) (lines : LinesAtContacts K P Q)
    {a b : BaseContact K} {U T : Set ↥(commonPlane P Q)}
    (ma : LocatedAt P Q a U) (mb : ModelAt Q P b σ T) :
    ∃ v, BoxTests (thickChart P (frameBase b.frame) σ 0) T (shifted U v) b.dir := by
  obtain ⟨x,hx,y,hy,eq,v,hv⟩ := ma.location
  have ker : LinearMap.ker (frameBase b.frame) = directions Q :=
    SetLike.ext fun z => mb.kernel z
  have nc : (sectionAt Q (commonPlane P Q) y).Nonempty :=
    ⟨0,by simpa [sectionAt] using hy⟩
  have kc := section_compact kq (commonPlane P Q) y
  have vc := section_convex vq (commonPlane P Q) y
  have positive : 0 < volume.real (T + sectionAt Q (commonPlane P Q) y) := by
    rw [hv,add_shifted_model,shifted_volume,add_comm]
    exact vol_pos (areas.full_models rfl kp vp kq vq ma mb.toLocatedAt)
  obtain ⟨fit,ends⟩ := mb.faces _ nc
  have run := lines a ma.kernel x hx y hy eq.symm (frameBase b.frame) σ ker ret
  have mass := thick_detectable hK sum kp vp dq dim ker ret kc vc nc positive fit no
  refine ⟨v,?_⟩
  rw [← hv]
  simp only [BoxTests,thick_vertical]
  exact ⟨kc,nc,run,fit,ends,mass⟩

theorem LastBox.exclude (hK : Body K) (sum : K = P+Q)
    (kp : IsCompact P) (vp : Convex ℝ P) (kq : IsCompact Q) (vq : Convex ℝ Q)
    (dq : finrank ℝ (directions Q) = 4) (dim : finrank ℝ (commonPlane P Q) = 2)
    (hp : p ∈ P) (ma : ∀ z, (A z).1 = π z)
    (ka : ∀ z, π z = 0 ↔ z ∈ directions Q) (kb : ∀ z, ρ z = 0 ↔ z ∈ directions P)
    (ha hb : X → X × X) (ba : ∀ z ∈ P, (φ (z-p)).1 = ha (π (z-p)))
    (bb : ∀ z ∈ Q, (φ (z-q)).1 = hb (ρ (z-q)))
    (into : ∀ w, φ.symm ((0,0),w) ∈ commonPlane P Q)
    {F : Family (plot π (fibreMap φ) P p)} {G : Family (plot ρ (fibreMap φ) Q q)}
    {e : PlaneFrame} (last : LastBox e F G) (tracked : Tracked K Q P ρ (fibreMap φ) q G)
    (areas : ContactAreas K P Q) (no : ¬ Splits (K-K)) (lines : LinesAtContacts K P Q) :
    False := by
  obtain ⟨s,hs⟩ := (dense_of_mem_residual F.generic).nonempty
  let i := F.plus ⟨s,hs⟩
  obtain ⟨fixed,frame,full,d,h,pd,ph,⟨j,hj⟩,⟨k,hk⟩,_⟩ := last
  obtain ⟨a,b,t⟩ := frame i
  obtain ⟨pa,pb⟩ := t.pos ⟨(F.shape i).convex,(F.shape i).isCompact,full i⟩
  let R := commonPlane P Q
  let ψ := φ.symm.toLinearEquiv.toLinearMap.comp (LinearMap.inr ℝ (X × X) X)
  let η := ψ.codRestrict R into
  have hη (w : X) : (η w : E) = φ.symm ((0,0),w) := rfl
  have inj : Function.Injective η := by
    intro x y he
    have eq := congrArg (fun w : R => (w : E)) he
    rw [hη,hη] at eq
    exact congrArg Prod.snd (φ.symm.injective eq)
  have sur : Function.Surjective η :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := η)
      (by rw [finrank_euclideanSpace_fin]; exact dim.symm)).mp inj
  let ι := (LinearEquiv.ofBijective η ⟨inj,sur⟩).toContinuousLinearEquiv
  let E' := ι.symm.trans e
  have back (x : X) : E' (η x) = e x := by
    change e (ι.symm (ι x)) = e x
    rw [ι.symm_apply_apply]
  have plain (S : Set X) : E' '' (η '' S) = e '' S := by
    rw [image_image]
    exact image_congr (fun z _ => back z)
  have moved (S : Set X) (v : R) :
      (fun z => E' (z+v)) '' shifted (η '' S) v = e '' S := by
    rw [Boundary.shifted,image_image]
    simp only [sub_add_cancel]
    exact plain S
  obtain ⟨N,hN⟩ := R.exists_isCompl
  let σ := R.projectionOnto N hN
  have ret : ∀ z : R, σ z = z := fun z => by unfold σ; rw [Submodule.projectionOnto_apply_left]
  have copies := F.lift_at fixed ma ha ba i
  rw [liftFibre_image A η hη] at copies
  have proj : ∀ z, (A z).1 = 0 ↔ z ∈ directions Q := fun z => by rw [ma]; exact ka z
  have minP := copies.paired (kp.image A.continuous)
  obtain ⟨_,ne⟩ := minP.data (kp.image A.continuous)
  obtain ⟨c,mc⟩ := model_at_minimum hK (sum.trans (add_comm _ _)) kp vp dq rfl ret proj ne minP
  rw [retract_inFibre ret (fun w => (proj w).mpr w.property.2)] at mc
  have test (l : G.idx) : ∃ v, BoxTests (thickChart P (frameBase c.frame) σ 0)
      (η '' F.sets i) (shifted (η '' G.sets l) v) c.dir := by
    obtain ⟨z,hz⟩ := located_of_tracked sum hp kb hb bb (inf_comm _ _) ret η hη tracked l
    exact tests_at hK sum kp vp kq vq dq dim ret areas no lines hz mc
  obtain ⟨v,x⟩ := test j
  obtain ⟨w,y⟩ := test k
  have nz : (0 : Set R).Nonempty := ⟨0,rfl⟩
  have fit : fits (thickChart P (frameBase c.frame) σ 0) (η '' F.sets i) := by
    simpa only [add_zero] using (mc.faces 0 nz).1
  have ker : LinearMap.ker (frameBase c.frame) = directions Q :=
    SetLike.ext fun z => mc.kernel z
  have base : Body (Prod.fst '' (thickChart P (frameBase c.frame) σ 0)) := by
    rw [thick_base nz]
    exact projected_body hK sum kp vp dq ker
  exact no_box_tests dim E' pa pb pd ph ((plain _).trans t.image)
    ((moved _ v).trans hj.image) ((moved _ w).trans hk.image) base
    (thick_compact kp (isCompact_singleton (x := (0 : R))))
    (thick_convex vp (convex_singleton (0 : R)))
    ((F.shape i).isCompact.image η.continuous_of_finiteDimensional)
    ((F.shape i).nonempty.image η) fit x y

/-- Applying the common test after exchange only changes the order of
the charts, the contacts and the two summands. -/
theorem no_last_boxes
    {F : Family (plot (rowMap φ) (fibreMap φ) P p)}
    {G : Family (plot (colMap φ) (fibreMap φ) Q q)}
    (hK : Body K) (split : PlaneOverlap K L P Q) (fail : ¬ Splits (K-K))
    (hp : p ∈ P) (hq : q ∈ Q)
    (ma : ∀ z, (A z).1 = (φ z).1.1) (mb : ∀ z, (B z).1 = (φ z).1.2)
    (ka : ∀ z, (φ z).1.1 = 0 ↔ z ∈ directions Q) (kb : ∀ z, (φ z).1.2 = 0 ↔ z ∈ directions P)
    (areas : ContactAreas K P Q) (lines : LinesAtContacts K P Q) (rev : LinesAtContacts K Q P)
    (tf : Tracked K P Q (rowMap φ) (fibreMap φ) p F)
    (tg : Tracked K Q P (colMap φ) (fibreMap φ) q G)
    (e : PlaneFrame) : ¬ (LastBox e F G ∨ LastBox e G F) := by
  have ba (z) (hz : z ∈ P) : (φ (z-p)).1 = (rowMap φ (z-p),0) :=
    Prod.ext rfl ((kb _).mpr (Submodule.subset_span ⟨z,hz,p,hp,rfl⟩))
  have bb (z) (hz : z ∈ Q) : (φ (z-q)).1 = (0,colMap φ (z-q)) :=
    Prod.ext ((ka _).mpr (Submodule.subset_span ⟨z,hz,q,hq,rfl⟩)) rfl
  have hq' (w : X) : φ.symm ((0,0),w) ∈ directions Q :=
    (ka _).mp (by rw [φ.apply_symm_apply])
  have hp' (w : X) : φ.symm ((0,0),w) ∈ directions P :=
    (kb _).mp (by rw [φ.apply_symm_apply])
  obtain ⟨sp,dp,dq,dim,_⟩ := split
  rintro (last|last)
  · exact LastBox.exclude hK sp.sum sp.left.1 sp.left.2.1 sp.right.1 sp.right.2.1
      dq dim hp ma ka kb (fun x => (x,0)) (fun y => (0,y)) ba bb
      (fun w => ⟨hp' w,hq' w⟩) last tg areas fail lines
  exact LastBox.exclude hK (sp.sum.trans (add_comm _ _))
    sp.right.1 sp.right.2.1 sp.left.1 sp.left.2.1 dp
    (by rw [commonPlane,inf_comm]; exact dim) hq mb kb ka (fun y => (0,y)) (fun x => (x,0))
    bb ba (fun w => ⟨hq' w,hp' w⟩) last tf (reverse_areas areas) fail rev

end Matheron.DoubleTilt.Rectangles
