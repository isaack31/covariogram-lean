import PlanarFour

/-! The two quotient frames and both pairs of exposed points are
constructed from the ranks of the summands. The good slopes contain
a product of residual sets, one for each projection. -/
open Set MeasureTheory Module Filter Matheron.Contact Matheron.Liu
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.Boundary
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "Frame" => (E ≃L[ℝ] (X × Y))
local notation "Second" => (Y ≃L[ℝ] (X × X))
variable {K L P Q : Set E} {e : Frame}

private theorem next_frame (ker : ∀ z, (e z).1 = 0 ↔ z ∈ directions P)
    (dim : finrank ℝ (commonPlane Q P) = 2) :
    ∃ f : Second, ∀ z, (f z).1 = 0 ↔ e.symm (0,z) ∈ directions Q := by
  let W := commonPlane Q P
  let m := (LinearMap.snd ℝ X Y).comp (e.toLinearEquiv.toLinearMap.comp W.subtype)
  have zero (u : W) : (e u).1 = 0 := (ker _).mpr u.property.2
  have inv (u : W) : e.symm (0,m u) = (u : E) := by
    change e.symm (0,(e u).2) = _
    rw [← zero u,Prod.mk.eta,e.symm_apply_apply]
  have inj : Function.Injective m := by
    intro x y he
    exact Subtype.ext ((inv x).symm.trans ((congrArg (fun z => e.symm (0,z)) he).trans (inv y)))
  obtain ⟨f,hf⟩ := quotient_frame (Z := X) (LinearMap.range m)
    (by rw [LinearMap.finrank_range_of_inj inj,finrank_euclideanSpace_fin]; exact dim) (by simp)
  refine ⟨f,fun z => (hf z).trans ?_⟩
  constructor
  · rintro ⟨u,rfl⟩
    rw [inv]
    exact u.property.1
  intro hz
  have hp := (ker _).mp (show (e (e.symm (0,z))).1 = 0 by simp)
  exact ⟨⟨_,hz,hp⟩,show (e (e.symm (0,z))).2 = z by simp⟩

private theorem fixed_level {f : Second}
    (ker : ∀ z, (f z).1 = 0 ↔ e.symm (0,z) ∈ directions Q)
    {x : X} (hx : x ∈ Prod.fst '' (e '' Q)) :
    (sec4 (e '' Q) x).Nonempty ∧ ∃ c, ∀ z ∈ sec4 (e '' Q) x, (f z).1 = c := by
  obtain ⟨⟨x,y⟩,⟨p,hp,eq⟩,rfl⟩ := hx
  refine ⟨⟨y,p,hp,eq⟩,(f y).1,?_⟩
  rintro z ⟨q,hq,eq'⟩
  have sub : e.symm (0,z-y) = q-p := by
    apply e.injective
    rw [e.apply_symm_apply,map_sub,eq',eq]
    exact Prod.ext (sub_self _).symm rfl
  have mem : q-p ∈ directions Q := Submodule.subset_span ⟨q,hq,p,hp,rfl⟩
  have h := (ker (z-y)).mpr (sub.symm ▸ mem)
  rwa [map_sub,Prod.fst_sub,sub_eq_zero] at h

private theorem opposite_points {Z : Type} {J : Set (X × Z)} (d : Body (Prod.fst '' J)) :
    ∀ᶠ r in residual ℝ, let u := unit2 0 + r • unit2 1
      ∃ x y, strictPeak J u x ∧ strictPeak J (-u) y := by
  filter_upwards [generic_exposed d] with r gen u
  have one (b : ℝ) (nz : b ≠ 0) : ∃ x, strictPeak J (b • u) x := by
    obtain ⟨x,hx,sup,face⟩ := gen b nz
    obtain ⟨p,hp,eq,_⟩ := d.max_support 0 (b • u)
    rw [sub_zero] at eq
    refine ⟨x,hx,fun y hy high => face y hy ?_⟩
    have low := d.le_support 0 (b • u) hy
    rw [sub_zero] at low
    exact le_antisymm low (eq.le.trans ((sup p hp).trans high))
  obtain ⟨x,hx⟩ := one 1 one_ne_zero
  obtain ⟨y,hy⟩ := one (-1) (by norm_num)
  exact ⟨x,y,by simpa using hx,by simpa using hy⟩

def planarSection (e : Frame) (f : Second) (Q : Set E) (x : X) :=
  Prod.snd '' (f '' sec4 (e '' Q) x)

/-- Every ambiguous split of ranks 4+4 with a two-dimensional
intersection gives the planar identity at two successive pairs of
opposite supports. No polynomial expansion is needed. -/
theorem two_descents (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (s : AmbiguousSplit K L Q P) (rank : finrank ℝ (directions P) = 4)
    (dim : finrank ℝ (commonPlane Q P) = 2) :
    ∃ (e : Frame) (f : Second),
      (∀ z, (e z).1 = 0 ↔ z ∈ directions P) ∧
      (∀ z, (f z).1 = 0 ↔ e.symm (0,z) ∈ directions Q) ∧
      ∃ R ∈ residual ℝ, ∃ S ∈ residual ℝ, ∀ r ∈ R, ∀ t ∈ S,
        let u := unit2 0 + r • unit2 1
        let v := unit2 0 + t • unit2 1
        let J := f '' (Prod.snd '' (e '' P))
        ∃ x y a b, strictPeak (e '' Q) u x ∧ strictPeak (e '' Q) (-u) y ∧
          strictPeak J v a ∧ strictPeak J (-v) b ∧
          FourSum (planarSection e f Q x) (-planarSection e f Q y) (sec4 J a) (-sec4 J b) := by
  obtain ⟨e,ker⟩ := rank_frame rank
  obtain ⟨f,ker'⟩ := next_frame ker dim
  let m := (LinearMap.fst ℝ X Y).comp e.toLinearEquiv.toLinearMap
  have ke : LinearMap.ker m = directions P := SetLike.ext fun z => ker z
  have base : Body (Prod.fst '' (e '' Q)) := by
    rw [image_image]
    exact projected_body hK s.sum s.left.1 s.left.2.1 rank ke
  obtain ⟨z,hz⟩ := hK.full.mono interior_subset
  rw [s.sum] at hz
  obtain ⟨_,_,p,hp,_⟩ := hz
  have const : ∀ x ∈ P, (e x).1 = (e p).1 := by
    intro x hx
    have mem : x-p ∈ directions P := Submodule.subset_span ⟨x,hx,p,hp,rfl⟩
    have h := (ker _).mpr mem
    rwa [map_sub,Prod.fst_sub,sub_eq_zero] at h
  have a := vertical_body e ker s.right.1 s.right.2.1 ⟨p,hp⟩
  let A := Prod.snd '' (e '' P)
  have plane : Body (Prod.fst '' (f '' A)) := by
    have cv : Convex ℝ (f '' A) := a.convex.linear_image f.toLinearEquiv.toLinearMap
    refine ⟨cv.linear_image (LinearMap.fst ℝ X X),
      (a.compact.image f.continuous).image continuous_fst,?_⟩
    exact ((a.full.image f).mono (f.isOpenMap.image_interior_subset A) |>.image Prod.fst).mono
      (isOpenMap_fst.image_interior_subset _)
  have cross := vertical_cross hK hL eq s.sum (by rw [s.diff,sub_eq_add_neg])
    const s.left.1 s.left.2.1 base a
  have first := cross.and (opposite_points base)
  have last := (FourSum.planar a.compact a.convex plane).and (opposite_points plane)
  refine ⟨e,f,ker,ker',_,first,_,last,?_⟩
  rintro r ⟨step,points⟩ t ⟨test,pair⟩ u w J
  obtain ⟨l,m',hl,hm⟩ := pair
  obtain ⟨x,y,hx,hy⟩ := points
  obtain ⟨nx,c,rc⟩ := fixed_level ker' hx.1
  obtain ⟨ny,d,td⟩ := fixed_level ker' hy.1
  have neg : ∀ p ∈ -sec4 (e '' Q) y, (f p).1 = -d := by
    intro p hp
    have h := td (-p) hp
    rw [map_neg,Prod.fst_neg] at h
    rw [← h,neg_neg]
  have k := s.left.1.image e.continuous
  have v : Convex ℝ (e '' Q) := s.left.2.1.linear_image e.toLinearEquiv.toLinearMap
  have result := test l m' hl hm (step x y hx hy)
    (sec4_compact k x) (slice_convex v x) nx rc
    (sec4_compact k y).neg (slice_convex v y).neg ny.neg neg
  rw [negative_vertical] at result
  exact ⟨x,y,l,m',hx,hy,hl,hm,result⟩

end Matheron.Boundary
