import CurveSplit
import GenericFibre
import MinimumModels

/-! A pair of opposite contacts on each side provides the two
section limits and the two exact faces used by the sign test.
No restriction is placed on the shapes at the other contacts
besides containing translates of the corresponding minimum. -/
open Set MeasureTheory Module Filter Matheron.Contact Matheron.Liu
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (E ≃L[ℝ] (X × Y))
variable {K L P Q : Set E} {W : Submodule ℝ E} {σ : E →ₗ[ℝ] W}
    {e : Frame} {R : Set Y} {f g : V → ℂ} {p q : E}

private theorem translate_section {x : E} (hx : x ∈ P)
    (ker : LinearMap.ker (frameBase e) = directions Q)
    (same : W = commonPlane P Q) (ret : ∀ z : W, σ z = z)
    {s : Y} (model : sec4 (e '' P) (e x).1 = (fun t => t-s) '' R) :
    ∃ v, sectionAt P W x = shifted (frameFibre e σ '' R) v := by
  subst W
  let d := frameFibre e σ s - σ (e.symm ((e x).1,0))
  have eq := (thick_copy model.ge σ (0 : Set ↥(commonPlane P Q))).2 model
  change sliceAt _ (frameBase e x) = shifted (_ + (0 : Set ↥(commonPlane P Q))) d at eq
  rw [thick_slice ker ret x hx,add_zero,add_zero] at eq
  refine ⟨d+σ x,?_⟩
  ext z
  have h : σ x + z ∈ σ x +ᵥ sectionAt P (commonPlane P Q) x ↔ z ∈ sectionAt P (commonPlane P Q) x := by
    constructor
    · rintro ⟨w,hw,he⟩
      exact add_left_cancel (show σ x+w = σ x+z from he) ▸ hw
    · exact fun hz => ⟨z,hz,rfl⟩
  rw [← h,eq]
  constructor
  · rintro ⟨v,hv,he⟩
    refine ⟨v,hv,?_⟩
    change v-d = σ x+z at he
    change v-(d+σ x) = z
    rw [← sub_sub,he,add_sub_cancel_left]
  · rintro ⟨v,hv,he⟩
    refine ⟨v,hv,?_⟩
    change v-(d+σ x) = z at he
    change v-d = σ x+z
    rw [← he]
    abel

theorem exposed_model (sum : K = P+Q) (hD : Body (Prod.fst '' (e '' K)))
    {u : X} {x y : E} (hx : x ∈ P) (hy : y ∈ Q)
    (same : W = commonPlane Q P) (ret : ∀ z : W, σ z = z)
    (proj : ∀ z, (e z).1 = 0 ↔ z ∈ directions P)
    (face : ∀ z ∈ Prod.fst '' (e '' K), ⟪u,z⟫ = hD.support 0 u → z = (e (x+y)).1)
    (copy : StrictCopy (e '' Q) R u) :
    ∃ v, sectionAt Q W y = shifted (frameFibre e σ '' R) v := by
  obtain ⟨z,hz,eq,_⟩ := hD.max_support 0 u
  rw [sub_zero] at eq
  have peak := face z hz eq.symm
  rw [peak] at eq
  obtain ⟨_,s,⟨_,⟨w,hw,rfl⟩,rfl⟩,single,model⟩ := copy
  have ow : (e (x+w)).1 ∈ Prod.fst '' (e '' K) :=
    ⟨_,⟨x+w,by rw [sum]; exact ⟨x,hx,w,hw,rfl⟩,rfl⟩,rfl⟩
  have le := hD.le_support 0 u ow
  rw [sub_zero,eq,map_add,map_add,Prod.fst_add,Prod.fst_add,inner_add_right,
    inner_add_right,add_le_add_iff_left] at le
  have ey := single (e y).1 ⟨_,⟨y,hy,rfl⟩,rfl⟩ le
  have ker : LinearMap.ker (frameBase e) = directions P := SetLike.ext fun z => proj z
  exact translate_section hy ker same ret (s := s) (by rw [ey,model])

structure LocatedAt (P Q : Set E) (a : BaseContact K) (U : Set ↥W) : Prop where
  kernel : ∀ z, (a.frame z).1 = 0 ↔ z ∈ directions P
  location : ∃ x ∈ P, ∃ y ∈ Q, a.x = (a.frame (x+y)).1 ∧ ∃ v, sectionAt Q W y = shifted U v

structure ModelAt (P Q : Set E) (a : BaseContact K) (σ : E →ₗ[ℝ] W) (U : Set ↥W) : Prop
    extends LocatedAt P Q a U where
  faces : ∀ C : Set ↥W, C.Nonempty →
    let J := thickChart Q (frameBase a.frame) σ C
    fits J (U+C) ∧ ∃ s d, tightFace J (U+C) a.dir s ∧ tightFace J (U+C) (-a.dir) d

/-- A least section attained at just one strictly exposed point gives
the volume limit at that point. No opposite section is used. -/
theorem contact_at_minimum (hK : Body K) (sum : K = P+Q)
    (same : W = commonPlane Q P) (ret : ∀ z : W, σ z = z)
    (proj : ∀ z, (e z).1 = 0 ↔ z ∈ directions P)
    (nr : R.Nonempty) (hits : TemplateHits (e '' Q) R)
    {u : X} (plus : StrictCopy (e '' Q) R u) :
    ∃ a : BaseContact K, a.frame = e ∧ a.dir = u ∧ LocatedAt P Q a (frameFibre e σ '' R) := by
  subst W
  obtain ⟨z,hz⟩ := hK.full.mono interior_subset
  rw [sum] at hz
  obtain ⟨p,hp,_,_,_⟩ := hz
  have vert : ∀ w ∈ e '' P, w.1 = (e p).1 := by
    rintro _ ⟨x,hx,rfl⟩
    have mem : x-p ∈ directions P := Submodule.subset_span ⟨x,hx,p,hp,rfl⟩
    have eq := (proj _).mpr mem
    rwa [map_sub,Prod.fst_sub,sub_eq_zero] at eq
  have ne : (e '' P).Nonempty := ⟨e p,p,hp,rfl⟩
  have im : e '' K = e '' Q + e '' P := by
    rw [sum,add_comm]
    exact image_add e.toLinearEquiv.toLinearMap
  have hit : TemplateHits (e '' K) (R + Prod.snd '' (e '' P)) :=
    im.symm ▸ hits.vertical vert
  have whole : StrictCopy (e '' K) (R + Prod.snd '' (e '' P)) u :=
    im.symm ▸ plus.vertical vert ne
  obtain ⟨x₀,s,hx₀,strict,copy⟩ := whole
  have face : ∀ y ∈ Prod.fst '' (e '' K),
      ⟪u,y⟫ = (frame_body e hK).support 0 u → y = x₀ := by
    intro y hy eq
    apply strict y hy
    rw [eq]
    have top := (frame_body e hK).le_support 0 u hx₀
    rw [sub_zero] at top
    exact top
  have cv : Convex ℝ (e '' K) := hK.convex.linear_image e.toLinearEquiv.toLinearMap
  have k := hK.compact.image e.continuous
  have low := hit.minimum k cv (nr.add (ne.image Prod.snd)) copy
  have avg := tilted_face_limit (frame_body e hK) u (fibreVolume_bounds k).1 low
    (fun t _ => volumeLevel_compact k t)
    (fun y hy eq => (congrArg (fibreVolume (e '' K)) (face y hy eq)).le)
  obtain ⟨_,⟨t,ht,rfl⟩,rfl⟩ := hx₀
  rw [sum] at ht
  obtain ⟨x,hx,y,hy,rfl⟩ := ht
  have pos := sum_fibre_pos hK sum proj hx hy rfl
  have model := exposed_model sum (frame_body e hK) hx hy rfl ret proj face plus
  exact ⟨⟨e,u,_,frame_body e hK,face,pos,avg⟩,rfl,rfl,proj,⟨x,hx,y,hy,rfl,model⟩⟩

theorem model_at_minimum (hK : Body K) (sum : K = P+Q) (kq : IsCompact Q) (vq : Convex ℝ Q)
    (dp : finrank ℝ (directions P) = 4) (same : W = commonPlane Q P) (ret : ∀ z : W, σ z = z)
    (proj : ∀ z, (e z).1 = 0 ↔ z ∈ directions P)
    (nr : R.Nonempty) (gen : PairedMinimum (e '' Q) R) :
    ∃ a : BaseContact K, ModelAt P Q a σ (frameFibre e σ '' R) := by
  subst W
  obtain ⟨u,plus,minus⟩ := gen.ends
  obtain ⟨a,fr,di,loc⟩ := contact_at_minimum hK sum rfl ret proj nr gen.hits plus
  have ker : LinearMap.ker (frameBase e) = directions P := SetLike.ext fun z => proj z
  have base := projected_body hK (sum.trans (add_comm _ _)) kq vq dp ker
  obtain ⟨v,hv⟩ := plus.thick_face base σ
  obtain ⟨w,hw⟩ := minus.thick_face base σ
  refine ⟨a,loc,fun C nc => ?_⟩
  rw [fr,di]
  exact ⟨gen.hits.fits kq vq nr nc σ,v,w,hv C nc,hw C nc⟩

theorem model_at (hK : Body K) (sum : K = P+Q) (kq : IsCompact Q) (vq : Convex ℝ Q)
    (dp : finrank ℝ (directions P) = 4) (same : W = commonPlane Q P) (ret : ∀ z : W, σ z = z)
    (proj : ∀ z, (e z).1 = 0 ↔ z ∈ directions P)
    (nr : R.Nonempty) (gen : GenericCopies (e '' Q) R) :
    ∃ a : BaseContact K, ModelAt P Q a σ (frameFibre e σ '' R) := by
  exact model_at_minimum hK sum kq vq dp same ret proj nr
    (gen.paired (kq.image e.continuous))

variable {a b : BaseContact K} {U T : Set ↥W}

theorem ModelAt.repeated (ma : ModelAt P Q a σ U) (mb : ModelAt Q P b σ T) :
    RepeatedAt P Q a b σ (T + U) := by
  obtain ⟨x,hx,y,hy,eq,v,hv⟩ := ma.location
  have nc : (sectionAt Q W y).Nonempty := ⟨0,by simpa [sectionAt] using hy⟩
  have shift (r : W) : shifted (T + sectionAt Q W y) r = shifted (T+U) (v+r) := by
    rw [hv]
    ext z
    constructor
    · rintro ⟨_,⟨t,ht,_,⟨w,hw,rfl⟩,rfl⟩,rfl⟩
      exact ⟨_,⟨t,ht,w,hw,rfl⟩,show t+w-(v+r) = t+(w-v)-r by abel⟩
    · rintro ⟨_,⟨t,ht,w,hw,rfl⟩,rfl⟩
      exact ⟨_,⟨t,ht,_,⟨w,hw,rfl⟩,rfl⟩,show t+(w-v)-r = t+w-(v+r) by abel⟩
  obtain ⟨all,s,d,plus,minus⟩ := mb.faces _ nc
  refine ⟨x,hx,y,hy,eq,?_,v+s,v+d,fun z hz e => (plus z hz e).trans (shift s),
    fun z hz e => (minus z hz e).trans (shift d)⟩
  intro z hz
  obtain ⟨r,sub⟩ := all z hz
  exact ⟨v+r,by rw [← shift]; exact sub⟩

theorem split_of_minimum_curve (hK : Body K) (fact : Factorization K L f g) (sum : K = P+Q)
    (kp : IsCompact P) (vp : Convex ℝ P) (kq : IsCompact Q) (vq : Convex ℝ Q)
    (dp : finrank ℝ (directions P) = 4) (dq : finrank ℝ (directions Q) = 4)
    (same : W = commonPlane P Q) (dim : finrank ℝ W = 2) (ret : ∀ z : W, σ z = z)
    (ef : UniformExpansion (recentered f p) {i | ∀ z ∈ directions Q, i z = 0})
    (eg : UniformExpansion (recentered g q) {i | ∀ z ∈ directions P, i z = 0})
    {e' : Frame} (pa : ∀ z, (e z).1 = 0 ↔ z ∈ directions P)
    (pb : ∀ z, (e' z).1 = 0 ↔ z ∈ directions Q)
    {S : Set Y} (kr : IsCompact R) (nr : R.Nonempty) (ks : IsCompact S) (ns : S.Nonempty)
    (ga : PairedMinimum (e '' Q) R) (gb : PairedMinimum (e' '' P) S)
    {u : ℝ → ↥W →L[ℝ] ℂ} (an : AnalyticOnNhd ℝ u univ) :
    let D := frameFibre e' σ '' S + frameFibre e σ '' R
    0 < volume.real D → SignTest D u →
      (∀ t, (∫ y in D, Complex.exp (u t y)) = 0) → Splits (K-K) := by
  intro D area sign zero
  obtain ⟨a,ma⟩ := model_at_minimum hK sum kq vq dp (same.trans (inf_comm _ _)) ret pa nr ga
  obtain ⟨b,mb⟩ := model_at_minimum hK (sum.trans (add_comm _ _)) kp vp dq same ret pb ns gb
  have kd : IsCompact D := (ks.image (frameFibre e' σ).continuous_of_finiteDimensional).add
    (kr.image (frameFibre e σ).continuous_of_finiteDimensional)
  have other := mb.repeated ma
  rw [add_comm] at other
  exact split_of_sign_curve hK fact sum kp vp kq vq dp dq same dim ret ma.kernel mb.kernel
    kd area (ma.repeated mb) other ef eg an sign zero

theorem split_of_common_curve (hK : Body K) (fact : Factorization K L f g) (sum : K = P+Q)
    (kp : IsCompact P) (vp : Convex ℝ P) (kq : IsCompact Q) (vq : Convex ℝ Q)
    (dp : finrank ℝ (directions P) = 4) (dq : finrank ℝ (directions Q) = 4)
    (same : W = commonPlane P Q) (dim : finrank ℝ W = 2) (ret : ∀ z : W, σ z = z)
    (ef : UniformExpansion (recentered f p) {i | ∀ z ∈ directions Q, i z = 0})
    (eg : UniformExpansion (recentered g q) {i | ∀ z ∈ directions P, i z = 0})
    {e' : Frame} (pa : ∀ z, (e z).1 = 0 ↔ z ∈ directions P)
    (pb : ∀ z, (e' z).1 = 0 ↔ z ∈ directions Q)
    {S : Set Y} (kr : IsCompact R) (nr : R.Nonempty) (ks : IsCompact S) (ns : S.Nonempty)
    (ga : GenericCopies (e '' Q) R) (gb : GenericCopies (e' '' P) S)
    {u : ℝ → ↥W →L[ℝ] ℂ} (an : AnalyticOnNhd ℝ u univ) :
    let D := frameFibre e' σ '' S + frameFibre e σ '' R
    0 < volume.real D → SignTest D u →
      (∀ t, (∫ y in D, Complex.exp (u t y)) = 0) → Splits (K-K) := by
  exact split_of_minimum_curve hK fact sum kp vp kq vq dp dq same dim ret ef eg
    pa pb kr nr ks ns (ga.paired (kq.image e.continuous)) (gb.paired (kp.image e'.continuous)) an

end Matheron.Boundary
