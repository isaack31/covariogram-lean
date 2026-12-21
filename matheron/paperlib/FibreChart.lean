import ThickInterior
import PeriodicContact
import FibreTilts

/-! The fibre of a Minkowski sum, expressed in the coordinates of the
other projection. Its translation is independent of the transform. -/
open Set Module Matheron.Contact
open scoped Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "Frame" => (E ≃L[ℝ] (X × Y))

variable {K P Q : Set E} {p : E →ₗ[ℝ] X}
    {q : E →ₗ[ℝ] ↥(commonPlane P Q)} {e : Frame}

/-- Every nonempty fibre contains a translate of the first summand.
Its four-dimensional volume is positive, including at a corner. -/
theorem sum_fibre_pos (hK : Body K) (sum : K = P+Q)
    (proj : ∀ x : E, (e x).1 = 0 ↔ x ∈ directions P)
    {p₀ q₀ : E} (hp : p₀ ∈ P) (hq : q₀ ∈ Q) {x : X} (hx : x = (e (p₀+q₀)).1) :
    0 < MeasureTheory.volume.real (sec4 (e '' K) x) := by
  let S := sec4 (e '' K) x
  let r := (LinearMap.snd ℝ X Y).comp e.toLinearEquiv.toLinearMap
  have inside (u : E) (hu : u ∈ P) : r (u+q₀) ∈ S := by
    refine ⟨u+q₀,by rw [sum]; exact ⟨u,hu,q₀,hq,rfl⟩,Prod.ext ?_ rfl⟩
    change (e (u+q₀)).1 = x
    rw [hx,← sub_eq_zero,← Prod.fst_sub,← map_sub,add_sub_add_right_eq_sub]
    exact (proj _).mpr (Submodule.subset_span ⟨u,hu,p₀,hp,rfl⟩)
  have vs : directions P ≤ (vectorSpan ℝ S).comap r := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,hu,v,hv,rfl⟩
    change r (u-v) ∈ vectorSpan ℝ S
    rw [show u-v = (u+q₀)-(v+q₀) by abel,map_sub]
    exact vsub_mem_vectorSpan ℝ (inside u hu) (inside v hv)
  have cv : Convex ℝ S := slice_convex (hK.convex.linear_image e.toLinearEquiv.toLinearMap) x
  apply Liu.vol_pos
  refine ⟨cv,sec4_compact (hK.compact.image e.continuous) x,?_⟩
  have hn : (affineSpan ℝ S : Set Y).Nonempty :=
    ⟨_,subset_affineSpan ℝ S (inside p₀ hp)⟩
  rw [cv.interior_nonempty_iff_affineSpan_eq_top,
    ← AffineSubspace.direction_eq_top_iff_of_nonempty hn,direction_affineSpan]
  apply top_unique
  intro y _
  have mem := vs ((proj (e.symm (0,y))).mp (by rw [e.apply_symm_apply]))
  change (e (e.symm (0,y))).2 ∈ vectorSpan ℝ S at mem
  rwa [e.apply_symm_apply] at mem

theorem fibre_coordinates (proj : ∀ x : E, (e x).1 = 0 ↔ x ∈ directions P)
    (dim : finrank ℝ (commonPlane P Q) = 2)
    (ker : LinearMap.ker p = directions Q) (ret : ∀ z : commonPlane P Q, q z = z) :
    ∃ b : Y ≃L[ℝ] (X × ↥(commonPlane P Q)), ∀ y : Y, b y = (p.prod q) (e.symm (0,y)) := by
  let m := (p.prod q).comp (e.symm.toLinearEquiv.toLinearMap.comp (LinearMap.inr ℝ X Y))
  have inj : Function.Injective m := by
    intro x y he
    rw [← sub_eq_zero,← map_sub] at he
    let a := e.symm (0,x-y)
    change (p a,q a) = ((0:X),(0:commonPlane P Q)) at he
    obtain ⟨hp,hq⟩ := Prod.mk.inj he
    have mem : a ∈ directions P := (proj _).mp (by unfold a; rw [e.apply_symm_apply])
    have mq : a ∈ directions Q := by rw [← ker,LinearMap.mem_ker]; exact hp
    let z : commonPlane P Q := ⟨a,mem,mq⟩
    have hz : z = 0 := (ret z).symm.trans hq
    have ha : e.symm (0,x-y) = 0 := congrArg Subtype.val hz
    rw [e.symm.map_eq_zero_iff] at ha
    exact sub_eq_zero.mp (congrArg Prod.snd ha)
  let b := LinearEquiv.ofInjectiveOfFinrankEq m inj
    (by rw [finrank_prod,dim,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin])
  exact ⟨b.toContinuousLinearEquiv,fun _ => rfl⟩

theorem fibre_thick_image (sum : K = P+Q)
    (proj : ∀ x : E, (e x).1 = 0 ↔ x ∈ directions P)
    (ker : LinearMap.ker p = directions Q) (ret : ∀ z : commonPlane P Q, q z = z)
    {p₀ q₀ : E} (hp : p₀ ∈ P) (hq : q₀ ∈ Q) {x : X} (hx : x = (e (p₀+q₀)).1)
    {b : Y ≃L[ℝ] (X × ↥(commonPlane P Q))}
    (link : ∀ y : Y, b y = (p.prod q) (e.symm (0,y))) :
    thickChart P p q (sectionAt Q (commonPlane P Q) q₀) =
      (fun y => b y - (p.prod q) (q₀ - e.symm (x,0))) '' sec4 (e '' K) x := by
  have slice (u : E) : (e (u+q₀)).1 = x ↔ u-p₀ ∈ directions P := by
    rw [← proj,hx,← sub_eq_zero,← Prod.fst_sub,← map_sub,add_sub_add_right_eq_sub]
  have translate (y : Y) : b y - (p.prod q) (q₀ - e.symm (x,0)) =
      (p.prod q) (e.symm (x,y) - q₀) := by
    rw [link,← map_sub,show e.symm (x,y) = e.symm (x,0) + e.symm (0,y) by rw [← map_add]; simp]
    congr 1
    abel
  have pair (u : E) (w : commonPlane P Q) :
      (p.prod q) (u+w) = (p u,q u+w) := by
    have pw : p w = 0 := LinearMap.mem_ker.mp (ker.symm ▸ w.property.2)
    change (p (u+w),q (u+w)) = _
    rw [map_add,map_add,pw,ret,add_zero]
  ext z
  constructor
  · rintro ⟨⟨u,w⟩,⟨hu,hw⟩,rfl⟩
    have hu' : u-p₀ ∈ directions P := Submodule.subset_span ⟨u,hu,p₀,hp,rfl⟩
    have side := (slice (u+w)).mpr (by
      rw [add_sub_right_comm]
      exact (directions P).add_mem hu' w.property.1)
    let y := (e (u+w+q₀)).2
    have eq : e (u+w+q₀) = (x,y) := Prod.ext side rfl
    refine ⟨y,⟨u+w+q₀,?_,eq⟩,?_⟩
    · rw [sum,add_assoc,add_comm (w:E) q₀]
      exact ⟨u,hu,q₀+w,hw,rfl⟩
    dsimp only
    rw [translate,← eq,e.symm_apply_apply,add_sub_cancel_right]
    exact pair u w
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨z,hz,hzy⟩ := hy
    rw [sum] at hz
    obtain ⟨u,hu,v,hv,rfl⟩ := hz
    have hp' : u+v-q₀-p₀ ∈ directions P :=
      (slice _).mp (by rw [sub_add_cancel,hzy])
    have hw : v-q₀ ∈ directions P := by
      have h := (directions P).sub_mem hp'
        (show u-p₀ ∈ directions P from Submodule.subset_span ⟨u,hu,p₀,hp,rfl⟩)
      rwa [show u+v-q₀-p₀-(u-p₀) = v-q₀ by abel] at h
    let w : commonPlane P Q := ⟨v-q₀,hw,Submodule.subset_span ⟨v,hv,q₀,hq,rfl⟩⟩
    have mem : w ∈ sectionAt Q (commonPlane P Q) q₀ := by
      change q₀+(v-q₀) ∈ Q
      simpa using hv
    refine ⟨(u,w),⟨hu,mem⟩,?_⟩
    dsimp only
    rw [translate,← hzy,e.symm_apply_apply,add_sub_assoc]
    exact (pair u w).symm

end Matheron.Boundary
