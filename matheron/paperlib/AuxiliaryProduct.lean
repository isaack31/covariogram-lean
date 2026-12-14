import FibreSums
import FibreTransfer
import ClassificationFour
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

open Set Module MeasureTheory
open scoped Pointwise
noncomputable section
namespace Matheron.Fibre

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "Plane" => ℝ × ℝ
section
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : Set (X × ℝ)} {T : Set Plane}
local notation "W" => (X × ℝ) × ℝ

/-- The test may have a two-dimensional first summand. Openness of
its horizontal projection suffices for a full-dimensional sum. -/
private theorem full_test (a : Source A) (v : Convex ℝ T) (h : (interior T).Nonempty) :
    (interior (fuse A T)).Nonempty := by
  rw [fuse_add]
  have conv := (a.convex.linear_image (left ℝ)).add (v.linear_image (right X))
  rw [conv.interior_nonempty_iff_affineSpan_eq_top]
  let D := affineSpan ℝ (left ℝ '' A + right X '' T)
  let U := {p : W | p.1.1 ∈ interior (Prod.fst '' A)}
  have op : IsOpen U := isOpen_interior.preimage (continuous_fst.comp continuous_fst)
  obtain ⟨x,hx⟩ := a.full
  have hn : U.Nonempty := ⟨((x,0),0),hx⟩
  apply top_unique
  rw [← op.affineSpan_eq_top hn]
  apply affineSpan_le.mpr
  rintro ⟨⟨y,s⟩,z⟩ hp
  obtain ⟨⟨u,t⟩,hu,e⟩ := (show y ∈ Prod.fst '' A from interior_subset hp)
  change u = y at e
  subst y
  let f : Plane →ᵃ[ℝ] W :=
    AffineMap.const ℝ Plane (left ℝ (u,t)) + (right X).toAffineMap
  have sub : interior T ⊆ (D.comap f : Set Plane) := by
    intro w hw
    exact subset_affineSpan ℝ (left ℝ '' A + right X '' T)
      (show f w ∈ _ from ⟨_,⟨_,hu,rfl⟩,_,⟨_,interior_subset hw,rfl⟩,rfl⟩)
  have top : D.comap f = ⊤ := top_unique
    ((isOpen_interior.affineSpan_eq_top h).symm.le.trans (affineSpan_le.mpr sub))
  have mem : f (s,z-t) ∈ D := (show (s,z-t) ∈ D.comap f by rw [top]; trivial)
  have eq : f (s,z-t) = ((u,s),z) := by
    change ((u+0,0+s),t+(z-t)) = _
    simp
  rwa [eq] at mem

private theorem pull (a : Source A) (c : IsCompact T) (v : Convex ℝ T)
    (h : (interior T).Nonempty) (e : E ≃ₗ[ℝ] W) : Body (e ⁻¹' fuse A T) := by
  let H := e.toContinuousLinearEquiv.toHomeomorph
  have eq : e ⁻¹' fuse A T = H.symm '' fuse A T := by
    ext x
    constructor
    · exact fun hx => ⟨H x,hx,H.symm_apply_apply x⟩
    · rintro ⟨y,hy,rfl⟩
      change H (H.symm y) ∈ fuse A T
      rwa [H.apply_symm_apply]
  have cv : Convex ℝ (fuse A T) := by
    rw [fuse_add]
    exact (a.convex.linear_image _).add (v.linear_image _)
  refine ⟨cv.linear_preimage e.toLinearMap,?_,?_⟩
  · rw [eq]
    exact (fuse_compact a.compact c).image H.symm.continuous
  · rw [eq,← H.symm.image_interior]
    exact (full_test a v h).image _

/-- Transfer to full-dimensional test bodies. Their charts may have
arbitrary horizontal dimension. -/
theorem test_pair [MeasureSpace X] [BorelSpace X]
    [(volume : Measure X).IsAddHaarMeasure]
    [MeasurableSpace E] [BorelSpace E] (a : Source A) (b : AsymmetricBody T)
    (m : Match A T) (e : E ≃ₗ[ℝ] W) :
    let P := e ⁻¹' fuse A T
    let Q := e ⁻¹' fuse A (-T)
    Body P ∧ Body Q ∧ covariogram P = covariogram Q ∧ ¬ Equivalent P Q := by
  let P := e ⁻¹' fuse A T
  let Q := e ⁻¹' fuse A (-T)
  have p := pull a b.compact b.convex b.full e
  have nT : (interior (-T)).Nonempty := by
    let H := Homeomorph.neg Plane
    have id : H '' T = -T := image_neg_eq_neg
    rw [← id,← H.image_interior]
    exact b.full.image _
  have q := pull a b.compact.neg b.convex.neg nT e
  have k : e '' P = fuse A T := image_preimage_eq _ e.surjective
  have l : e '' Q = fuse A (-T) := image_preimage_eq _ e.surjective
  have eq := (match_iff p q (e := e) (s := 0) (t := 0) (A := A) (B := T)
    (by simpa only [sub_zero] using k) (by simpa only [sub_zero] using l)).mp m
  have ca := a.compact.image (left ℝ).continuous_of_finiteDimensional
  have cb := b.compact.image (right X).continuous_of_finiteDimensional
  have va := a.convex.linear_image (left ℝ)
  have vb := b.convex.linear_image (right X)
  have na : ¬ HasCentre (left ℝ '' A) := by
    intro h
    let f : W →ₗ[ℝ] (X × ℝ) :=
      ((LinearMap.fst ℝ _ _).comp (LinearMap.fst ℝ _ _)).prod (LinearMap.snd ℝ _ _)
    have hx : f '' (left ℝ '' A) = A := by rw [image_image]; exact image_id _
    exact a.asymmetric (hx ▸ centre_of_map (f := f) h)
  have nb : ¬ HasCentre (right X '' T) := by
    intro h
    let f : W →ₗ[ℝ] Plane :=
      ((LinearMap.snd ℝ _ _).comp (LinearMap.fst ℝ _ _)).prod (LinearMap.snd ℝ _ _)
    have hx : f '' (right X '' T) = T := by rw [image_image]; exact image_id _
    exact b.asymmetric (hx ▸ centre_of_map (f := f) h)
  rw [fuse_add] at k
  rw [fuse_add,image_neg] at l
  exact ⟨p,q,eq,sum_bad e ca va na cb vb nb k l⟩

end

local notation "W" => (Plane × ℝ) × ℝ
variable {A : Set (Plane × ℝ)} {T : Set Plane}

def proj (e : W ≃ₗ[ℝ] (Plane × Plane)) : W →ₗ[ℝ] W :=
  e.symm.toLinearMap.comp ((LinearMap.inl ℝ Plane Plane).comp
    ((LinearMap.fst ℝ Plane Plane).comp e.toLinearMap))

theorem proj_apply (e : W ≃ₗ[ℝ] (Plane × Plane)) (x : W) :
    e (proj e x) = ((e x).1,0) := e.apply_symm_apply _

private theorem projected {P : Set E₄} (e : E₄ ≃ₗ[ℝ] W)
    (d : E₄ ≃ₗ[ℝ] (Plane × Plane)) {C D : Set Plane} {s : Plane × Plane}
    (p : (fun x => d x - s) '' P = C ×ˢ D) :
    Mix (proj (e.symm.trans d)) (e '' P) := by
  let j := e.symm.trans d
  have test (u : W) : u ∈ e '' P ↔ j u - s ∈ C ×ˢ D := by
    rw [← p]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,by simp [j]⟩
    · rintro ⟨x,hx,eq⟩
      exact ⟨x,hx,j.injective (by simpa [j] using sub_left_inj.mp eq)⟩
  intro x hx y hy
  rw [test,map_add,proj_apply,map_sub]
  have a := (test x).mp hx
  have b := (test y).mp hy
  simpa only [mem_prod,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    add_sub_cancel,add_zero] using (show (j x).1 - s.1 ∈ C ∧ (j y).2 - s.2 ∈ D from ⟨a.1,b.2⟩)

/-- The four-dimensional theorem forces both summands of the test
body to split under one and the same projection. -/
theorem test_mix (a : Source A) (b : AsymmetricBody T) (m : Match A T) :
    ∃ e : W ≃ₗ[ℝ] (Plane × Plane),
      Mix (proj e) (left ℝ '' A) ∧ Mix (proj e) (right Plane '' T) := by
  let e : E₄ ≃ₗ[ℝ] W := LinearEquiv.ofFinrankEq _ _ (by simp [finrank_prod])
  obtain ⟨p,q,eq,bad⟩ := test_pair a b m e
  have k : e '' (e ⁻¹' fuse A T) = left ℝ '' A + right Plane '' T :=
    (image_preimage_eq _ e.surjective).trans (fuse_add _ _)
  have ca := a.compact.image (left ℝ).continuous_of_finiteDimensional
  have cb := b.compact.image (right Plane).continuous_of_finiteDimensional
  have va := a.convex.linear_image (left ℝ)
  have vb := b.convex.linear_image (right Plane)
  obtain ⟨d,C,D,s,_,_,_,x,_⟩ := (classification_four p q).mp ⟨eq,bad⟩
  have mix := projected e d x
  rw [k] at mix
  refine ⟨_,mix.summand ca va cb ((b.full.mono interior_subset).image _),?_⟩
  rw [add_comm] at mix
  have ne : A.Nonempty := by
    obtain ⟨_,⟨w,hw,_⟩⟩ := a.full.mono interior_subset
    exact ⟨w,hw⟩
  exact mix.summand cb vb ca (ne.image _)

end Matheron.Fibre
