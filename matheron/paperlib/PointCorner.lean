import SharedChart
import PointFactor
import ThickInterior

/-! The singleton alternative on actual summands. One chart can
be used in both orientations even when the other end of the
normal line does not define a contact. -/
open Set MeasureTheory Module Filter Polynomial Matheron.Liu
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
local notation "X₄" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
variable {K L P Q : Set E} {W : Submodule ℝ E} {σ : E →ₗ[ℝ] W}
    {a b : BaseContact K} {f g Z : V → ℂ} {p q x y : E} {n l : ℕ}
    {R S : ℂ → ℂ[X]}

theorem contact_exposed (sum : K = P+Q) (hy : y ∈ Q) (loc : b.x = (b.frame (x+y)).1) :
    let π := frameBase b.frame
    ∀ z ∈ π '' P, ⟪b.dir,π x⟫ ≤ ⟪b.dir,z⟫ → z = π x := by
  intro π z hz le
  obtain ⟨u,hu,rfl⟩ := hz
  have h := b.body.le_support 0 b.dir
    (show π (u+y) ∈ Prod.fst '' (b.frame '' K) from
      ⟨_,⟨u+y,by rw [sum]; exact ⟨u,hu,y,hy,rfl⟩,rfl⟩,rfl⟩)
  rw [sub_zero] at h
  obtain ⟨z,hz,eq,_⟩ := b.body.max_support 0 b.dir
  rw [sub_zero] at eq
  have support := b.unique _ hz eq.symm
  rw [support,loc] at eq
  have low : b.body.support 0 b.dir ≤ ⟪b.dir,π (u+y)⟫ := by
    change b.body.support 0 b.dir = ⟪b.dir,π (x+y)⟫ at eq
    rw [eq,map_add,map_add,inner_add_right,inner_add_right]
    exact add_le_add_left le _
  have same := b.unique (π (u+y))
    ⟨_,⟨u+y,by rw [sum]; exact ⟨u,hu,y,hy,rfl⟩,rfl⟩,rfl⟩ (le_antisymm h low)
  rw [loc] at same
  change π (u+y) = π (x+y) at same
  rwa [map_add,map_add,add_left_inj] at same

private theorem chart_data (hK : Body K) (sum : K = P+Q)
    (kp : IsCompact P) (vp : Convex ℝ P) (dq : finrank ℝ (directions Q) = 4)
    (same : W = commonPlane P Q) (dim : finrank ℝ W = 2)
    (pb : ∀ z, (b.frame z).1 = 0 ↔ z ∈ directions Q)
    (ret : ∀ z : W, σ z = z) :
    let J := thickChart P (frameBase b.frame) σ {0}
    IsCompact J ∧ Convex ℝ J ∧ Body (Prod.fst '' J) ∧
      ∃ z ∈ Prod.fst '' J, (interior (sliceAt J z)).Nonempty := by
  subst W
  let π := frameBase b.frame
  have ker : LinearMap.ker π = directions Q := SetLike.ext fun z => pb z
  have nc := singleton_nonempty (0 : ↥(commonPlane P Q))
  refine ⟨thick_compact kp isCompact_singleton,thick_convex vp (convex_singleton _),?_,
    thick_interior hK sum vp dq dim ker ret nc⟩
  rw [thick_base nc]
  exact projected_body hK sum kp vp dq ker

private theorem exposed_singleton (sum : K = P+Q)
    (same : W = commonPlane P Q) (pb : ∀ z, (b.frame z).1 = 0 ↔ z ∈ directions Q)
    (ret : ∀ z : W, σ z = z) (hx : x ∈ P) (hy : y ∈ Q)
    (loc : b.x = (b.frame (x+y)).1) (tiny : sectionAt P W x = {0}) :
    let J := thickChart P (frameBase b.frame) σ {0}
    ∀ bj : Body (Prod.fst '' J), ∀ z ∈ Prod.fst '' J,
      ⟪b.dir,z⟫ = bj.support 0 b.dir → sliceAt J z ⊆ {σ x} := by
  subst W
  intro J bj z hz eq
  let π := frameBase b.frame
  have ker : LinearMap.ker π = directions Q := SetLike.ext fun w => pb w
  have base : Prod.fst '' J = π '' P := thick_base (singleton_nonempty _)
  have low := bj.le_support 0 b.dir
    (show π x ∈ Prod.fst '' J from base.symm ▸ mem_image_of_mem π hx)
  rw [sub_zero] at low
  change ⟪b.dir,π x⟫ ≤ bj.support 0 b.dir at low
  rw [← eq] at low
  rw [base] at hz
  rw [contact_exposed sum hy loc z hz low]
  unfold J
  rw [thick_slice ker ret x hx,tiny]
  simp

theorem no_point_corner (hK : Body K) (sum : K = P+Q)
    (kp : IsCompact P) (vp : Convex ℝ P) (kq : IsCompact Q) (vq : Convex ℝ Q)
    (dp : finrank ℝ (directions P) = 4) (dq : finrank ℝ (directions Q) = 4)
    (same : W = commonPlane P Q) (dim : finrank ℝ W = 2)
    (pa : ∀ z, (a.frame z).1 = 0 ↔ z ∈ directions P)
    (pb : ∀ z, (b.frame z).1 = 0 ↔ z ∈ directions Q)
    (ret : ∀ z : W, σ z = z) (hx : x ∈ P) (hy : y ∈ Q) (xa : a.x = (a.frame (x+y)).1)
    (prodK : ∀ z, exponentialTransform K z = f z * g z)
    (sf : ShiftBound f) (sg : ShiftBound g) (af : Along (recentered f p) b.axis n)
    (ag : Along (recentered g q) a.axis l)
    (other : TiltRow K g f q p a.axis b.axis l n 0 Z S) (nz : (S 0).coeff l ≠ 0)
    (tiny : ¬ (sectionAt P W x + sectionAt Q W y).Nontrivial)
    {B C : ℝ} :
    let J := thickChart P (frameBase b.frame) σ (sectionAt Q W y)
    (∀ᶠ t : ℝ in atTop, t^2 * areaMean J b.dir t ≤ B) →
    (∀ᶠ t : ℝ in atTop, t^2 * areaMean J b.dir (-t) ≤ C) → False := by
  have eq : sectionAt Q W y = {0} := by
    have z : (0:W) ∈ sectionAt P W x := by simpa [sectionAt] using hx
    have w : (0:W) ∈ sectionAt Q W y := by simpa [sectionAt] using hy
    refine eq_singleton_iff_unique_mem.mpr ⟨w,fun v hv => ?_⟩
    exact by_contradiction fun ne => tiny
      ⟨v,⟨0,z,v,hv,zero_add v⟩,0,⟨0,z,0,w,zero_add _⟩,ne⟩
  rw [eq]
  intro J plus minus
  have flip := sum.trans (add_comm _ _)
  have sw : W = commonPlane Q P := same.trans (inf_comm _ _)
  obtain ⟨ki,ci,bi,i₀,hi,fi⟩ := chart_data hK flip kq vq dp sw dim pa ret
  obtain ⟨kj,cj,bj,j₀,hj,fj⟩ := chart_data hK sum kp vp dq same dim pb ret
  obtain ⟨d,e,pd,pe,joint⟩ := shared_transform hK sum kp kq same dim pa pb ret hx hy bi bj
  rw [add_comm x y] at xa
  have pt := exposed_singleton flip sw pa ret hy hx xa eq bi
  refine no_point_factor (Cneg := C) ki kj ci cj dim bi bj hi fi hj fj pt plus ?_
    hK prodK (baseAxis_real _ _) (baseAxis_real _ _) sf sg af ag other nz pd pe joint
  simpa only [areaMean,tiltedMean,neg_smul,smul_neg,J] using minus

end Matheron.Boundary
