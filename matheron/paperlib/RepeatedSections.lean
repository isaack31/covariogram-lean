import OppositeFibres
import ProductPlane
import SelectedSix

/-! Repeated sections in dimension six. A repeated but asymmetric
shape at opposite generic contacts already forces a product. Neither
a polynomial expansion nor a model common to all slopes is used. -/
open Set MeasureTheory Module Filter Matheron.Contact Matheron.Liu
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "Frame" => (E ≃L[ℝ] (X × Y))
variable {K L P Q : Set E} {e : Frame} {R : Set Y}

private def up (e : Frame) : Y →ₗ[ℝ] E :=
  e.symm.toLinearEquiv.toLinearMap.comp (LinearMap.inr ℝ X Y)

private theorem copy_data {u : X} (k : IsCompact Q) (v : Convex ℝ Q)
    (ker : ∀ z, (e z).1 = 0 ↔ z ∈ directions P) (h : StrictCopy (e '' Q) R u) :
    IsCompact R ∧ Convex ℝ R ∧ R.Nonempty ∧
      ∀ a ∈ R, ∀ b ∈ R, up e (a-b) ∈ (directions P ⊓ directions Q : Submodule ℝ E) := by
  obtain ⟨x,s,⟨p,hp,rfl⟩,_,eq⟩ := h
  have back : (fun y => s+y) '' sec4 (e '' Q) p.1 = R := by
    rw [eq,image_image]
    simp
  have ne : (sec4 (e '' Q) p.1).Nonempty := ⟨p.2,hp⟩
  have cv : Convex ℝ (sec4 (e '' Q) p.1) :=
    slice_convex (v.linear_image e.toLinearEquiv.toLinearMap) p.1
  refine ⟨back ▸ (sec4_compact (k.image e.continuous) _).image (continuous_const.add continuous_id),
    back ▸ cv.translate s,back ▸ ne.image _,?_⟩
  have mem (a) (ha : a ∈ R) : e.symm (p.1,a-s) ∈ Q := by
    have f : a-s ∈ sec4 (e '' Q) p.1 := eq.symm ▸ mem_image_of_mem (fun z => z-s) ha
    obtain ⟨q,hq,h⟩ := f
    rwa [← h,e.symm_apply_apply]
  intro a ha b hb
  refine ⟨(ker _).mp (by change (e (e.symm (0,a-b))).1 = 0; simp),?_⟩
  apply Submodule.subset_span
  refine ⟨_,mem a ha,_,mem b hb,?_⟩
  change e.symm (p.1,a-s) - e.symm (p.1,b-s) = e.symm (0,a-b)
  rw [← map_sub,Prod.mk_sub_mk,sub_self,sub_sub_sub_cancel_right]

private theorem mixed_translates {c : X} (n : P.Nonempty)
    (vert : ∀ p ∈ P, (e p).1 = c) (ker : ∀ z, (e z).1 = 0 ↔ z ∈ directions P)
    {r : Y →ₗ[ℝ] Y} (mix : Fibre.Mix r (Prod.snd '' (e '' P)))
    (proj : ∀ z, up e (r z) ∈ (directions P ⊓ directions Q : Submodule ℝ E) ∧
      (up e z ∈ (directions P ⊓ directions Q : Submodule ℝ E) → r z = z)) :
    TranslatedSections P (directions Q) := by
  let f := (LinearMap.snd ℝ X Y).comp e.toLinearEquiv.toLinearMap
  let m := (up e).comp (r.comp f)
  refine translates_of_mixing n (r := m) ?_ (fun z => (proj (f z)).1) ?_
  · intro x hx y hy
    obtain ⟨_,⟨z,hz,rfl⟩,eq⟩ := mix _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    have id : y + m (x-y) = z := by
      apply e.injective
      change e (y + e.symm (0,r (f (x-y)))) = e z
      rw [map_add,e.apply_symm_apply,map_sub]
      exact Prod.ext (by simp [vert y hy,vert z hz]) eq.symm
    rwa [id]
  · intro x hx
    have right : up e (f x) = x := by
      change e.symm (0,(e x).2) = x
      rw [← (ker _).mpr hx.1,Prod.mk.eta,e.symm_apply_apply]
    change up e (r (f x)) = x
    rw [(proj (f x)).2 (by rwa [right]),right]

theorem split_of_section_pair (hK : Body K) (sum : K = Q+P)
    (kp : IsCompact P) (vp : Convex ℝ P) (ap : ¬ HasCentre P)
    (kq : IsCompact Q) (vq : Convex ℝ Q)
    (dq : finrank ℝ (directions Q) = 4)
    (d : finrank ℝ (directions P ⊓ directions Q : Submodule ℝ E) = 2)
    (ker : ∀ z, (e z).1 = 0 ↔ z ∈ directions P)
    {u : X} (plus : StrictCopy (e '' Q) R u) (sym : ¬ HasCentre R)
    (pair : IsCompact R → Convex ℝ R → R.Nonempty →
      let A := Prod.snd '' (e '' P)
      ∀ w, Fibre.pair (A+R) w = Fibre.pair (A + -R) w) : Splits K := by
  obtain ⟨x,hx⟩ := hK.full.mono interior_subset
  rw [sum] at hx
  obtain ⟨_,_,p,hp,_⟩ := hx
  have vert (y) (hy : y ∈ P) : (e y).1 = (e p).1 := by
    rw [← sub_eq_zero,← Prod.fst_sub,← map_sub,ker]
    exact Submodule.subset_span ⟨y,hy,p,hp,rfl⟩
  have hA := vertical_body e ker kp vp ⟨p,hp⟩
  have na : ¬ HasCentre (Prod.snd '' (e '' P)) := by
    rw [image_image]
    exact Fibre.no_centre_image ap e.toLinearEquiv
      ((LinearMap.snd ℝ X Y).comp e.toLinearEquiv.toLinearMap) (LinearMap.inr ℝ X Y) ((e p).1,0)
      (by intro y hy; exact Prod.ext (by simpa using vert y hy) (by simp))
  obtain ⟨k,v,n,sub⟩ := copy_data kq vq ker plus
  have inj : Function.Injective (up e) := fun _ _ h => (Prod.mk.inj (e.symm.injective h)).2
  obtain ⟨r,mix,proj⟩ := plane_mixing hA na k v n sym (pair k v n) (up e) inj _ d sub
  exact splits_of_translates hK (sum.trans (add_comm _ _)) kp vp dq
    (mixed_translates ⟨p,hp⟩ vert ker mix proj)

/-- At generic opposite supports, a repeated shape on the second
summand either has a centre or forces the whole body to split. -/
theorem opposed_shape_or_split (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (sum : K = Q+P) (diff : L = Q + -P)
    (kp : IsCompact P) (vp : Convex ℝ P) (ap : ¬ HasCentre P)
    (kq : IsCompact Q) (vq : Convex ℝ Q)
    (dp : finrank ℝ (directions P) = 4) (dq : finrank ℝ (directions Q) = 4)
    (d : finrank ℝ (directions P ⊓ directions Q : Submodule ℝ E) = 2)
    (ker : ∀ z, (e z).1 = 0 ↔ z ∈ directions P) :
    ∀ᶠ r in residual ℝ, let u := unit2 0 + r • unit2 1
      ∀ R, StrictCopy (e '' Q) R u → StrictCopy (e '' Q) R (-u) → HasCentre R ∨ Splits K := by
  obtain ⟨x,hx⟩ := hK.full.mono interior_subset
  rw [sum] at hx
  obtain ⟨_,_,p,hp,_⟩ := hx
  have vert (y) (hy : y ∈ P) : (e y).1 = (e p).1 := by
    rw [← sub_eq_zero,← Prod.fst_sub,← map_sub,ker]
    exact Submodule.subset_span ⟨y,hy,p,hp,rfl⟩
  have hA := vertical_body e ker kp vp ⟨p,hp⟩
  let f := (LinearMap.fst ℝ X Y).comp e.toLinearEquiv.toLinearMap
  have body : Body (Prod.fst '' (e '' Q)) := by
    rw [image_image]
    exact projected_body hK sum kq vq dp (p := f) (Submodule.ext ker)
  have pair := vertical_pair hK hL eq sum diff vert kq vq body hA
  filter_upwards [pair] with r step u R plus minus
  by_cases sym : HasCentre R
  · exact Or.inl sym
  right
  exact split_of_section_pair hK sum kp vp ap kq vq dq d ker plus sym
    (fun k _ _ => step R k plus minus)

/-- For an irreducible pair the generic model is necessarily central. -/
theorem copies_centre (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (sum : K = Q+P) (diff : L = Q + -P)
    (kp : IsCompact P) (vp : Convex ℝ P) (ap : ¬ HasCentre P)
    (kq : IsCompact Q) (vq : Convex ℝ Q)
    (dp : finrank ℝ (directions P) = 4) (dq : finrank ℝ (directions Q) = 4)
    (d : finrank ℝ (directions P ⊓ directions Q : Submodule ℝ E) = 2)
    (ker : ∀ z, (e z).1 = 0 ↔ z ∈ directions P)
    (g : GenericCopies (e '' Q) R) (no : ¬ Splits K) : HasCentre R := by
  have h := opposed_shape_or_split hK hL eq sum diff kp vp ap kq vq dp dq d ker
  obtain ⟨T,ht,t⟩ := g
  obtain ⟨x,hx,xt⟩ := (dense_of_mem_residual (inter_mem h ht)).nonempty
  have a := t x xt 1 one_ne_zero
  have b := t x xt (-1) (by norm_num)
  simp only [one_smul,neg_smul] at a b
  exact (hx R a b).resolve_right no

end Matheron.Boundary
