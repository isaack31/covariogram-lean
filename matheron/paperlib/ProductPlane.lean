import IrreducibleSix
import FibreSums
import ClassificationFour
import TransformCoordinates

/-! A planar summand of a four-dimensional ambiguous pair forces a
product along its own direction plane. We use the second factor in
the classification and its actual variation on the planar summand. -/
open Set Module Matheron.Fibre
open scoped Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "Pair" => ℝ × ℝ
local notation "Y" => EuclideanSpace ℝ (Fin 4)

theorem plane_spanned {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] (dim : finrank ℝ Z = 2) {D : Set Z} (k : IsCompact D) (v : Convex ℝ D)
    (n : D.Nonempty) (no : ¬ HasCentre D) {S : Submodule ℝ Z}
    (h : ∀ x ∈ D, ∀ y ∈ D, x-y ∈ S) : S = ⊤ := by
  obtain ⟨z,hz⟩ := n
  by_contra small
  have d : finrank ℝ S < 2 := by
    by_contra! h2
    exact small (Submodule.eq_of_le_of_finrank_le le_top (by
      rw [finrank_top,dim]; exact h2))
  have one : finrank ℝ S = 1 := by
    by_contra h1
    have zero : S = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    apply no
    apply centre_of_closed (z+z)
    intro x hx
    have eq := h x hx z hz
    rw [zero,Submodule.mem_bot,sub_eq_zero] at eq
    simpa [eq] using hz
  obtain ⟨T,st⟩ := S.exists_isCompl
  let w : S ≃ₗ[ℝ] ℝ := LinearEquiv.ofFinrankEq _ _ (by simpa using one)
  let f := w.toLinearMap.comp (S.projectionOnto T st)
  let j := S.subtype.comp w.symm.toLinearMap
  have e (x) (hx : x ∈ D) : (LinearEquiv.refl ℝ Z) x = j (f x) + (z-j (f z)) := by
    let a : S := ⟨x-z,h x hx z hz⟩
    have fix : j (f (x-z)) = x-z := by
      change ((w.symm (w (S.projectionOnto T st (a:Z)))) : Z) = (a:Z)
      rw [Submodule.projectionOnto_apply_left,w.symm_apply_apply]
    rw [map_sub,map_sub] at fix
    change x = _
    rw [show j (f x) + (z - j (f z)) = j (f x) - j (f z) + z by abel,fix,sub_add_cancel]
  exact no_centre_image no (LinearEquiv.refl ℝ Z) f j _ e
    (segment_centre (k.image f.continuous_of_finiteDimensional) (v.linear_image f)
      ((show D.Nonempty from ⟨z,hz⟩).image f))

variable {A R : Set Y}

theorem full_vertical_sum (a : Body A) (k : IsCompact R) (v : Convex ℝ R) (n : R.Nonempty) :
    Body (A+R) := by
  refine ⟨a.convex.add v,a.compact.add k,?_⟩
  obtain ⟨z,hz⟩ := n
  apply (a.full.image (Homeomorph.addRight z)).mono
  rw [(Homeomorph.addRight z).image_interior]
  exact interior_mono (by rintro _ ⟨w,hw,rfl⟩; exact ⟨w,hw,z,hz,rfl⟩)

theorem plane_mixing (a : Body A) (na : ¬ HasCentre A)
    (k : IsCompact R) (v : Convex ℝ R) (n : R.Nonempty) (nr : ¬ HasCentre R)
    (pair : ∀ w, Fibre.pair (A+R) w = Fibre.pair (A + -R) w)
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (j : Y →ₗ[ℝ] Z) (jinj : Function.Injective j) (W : Submodule ℝ Z) (d : finrank ℝ W = 2)
    (sub : ∀ u ∈ R, ∀ z ∈ R, j (u-z) ∈ W) :
    ∃ r : Y →ₗ[ℝ] Y, Mix r A ∧ ∀ z, j (r z) ∈ W ∧ (j z ∈ W → r z = z) := by
  have h := full_vertical_sum a k v n
  have l := full_vertical_sum a k.neg v.neg n.neg
  have eq := (covariogram_iff_exponential_product h l).mpr pair
  have bad := sum_bad (LinearEquiv.refl ℝ Y) a.compact a.convex na k v nr
    (K := A+R) (L := A + -R) (Set.image_id _) (Set.image_id _)
  obtain ⟨e,C,D,s,t,c,b,p,q⟩ := (classification_four h l).mp ⟨eq,bad⟩
  have mem := ProductCoordinates.of_images p q
  let f := (LinearMap.snd ℝ Pair Pair).comp e.toLinearMap
  let i := e.symm.toLinearMap.comp (LinearMap.inr ℝ Pair Pair)
  let r := i.comp f
  have er (z : Y) : e (r z) = (0,(e z).2) := e.apply_symm_apply _
  have mix : Mix r (A+R) := by
    intro x hx y hy
    rw [mem.first,map_add,er,map_sub]
    simp only [Prod.fst_add,Prod.snd_add,Prod.snd_sub,add_zero,
      show (e y).2 + ((e x).2 - (e y).2) = (e x).2 by abel]
    exact ⟨((mem.first y).mp hy).1,((mem.first x).mp hx).2⟩
  have mr : Mix r R := by
    rw [add_comm] at mix
    exact mix.summand k v a.compact (a.full.mono interior_subset)
  have no : ¬ HasCentre (f '' R) := by
    rintro ⟨g,hg⟩
    obtain ⟨u,hu⟩ := c.full.mono interior_subset
    apply b.asymmetric
    apply centre_of_closed (t.2-s.2+g)
    intro y hy
    let z := e.symm (u+s.1,y+s.2)
    have ez : e z = (u+s.1,y+s.2) := e.apply_symm_apply _
    have hz : z ∈ A+R := (mem.first _).mpr (by simpa [ez] using And.intro hu hy)
    obtain ⟨a,ha,w,hw,aw⟩ := hz
    obtain ⟨w',hw',ew⟩ := (hg _).mp (mem_image_of_mem f hw)
    have hd := ((mem.second (a + -w')).mp ⟨_,ha,_,Set.neg_mem_neg.mpr hw',rfl⟩).2
    change a + w = z at aw
    have add : f a + f w = y + s.2 := by
      rw [← map_add,aw]
      exact congrArg Prod.snd ez
    change t.2 - f (a + -w') ∈ D at hd
    rw [map_add,map_neg,ew,show t.2 - (f a + -(g-f w)) =
      t.2 - (f a + f w) + g by abel,add] at hd
    rwa [show t.2-s.2+g-y = t.2-(y+s.2)+g by abel]
  let m := j.comp i
  have span : W.comap m = ⊤ := by
    apply plane_spanned (by simp [finrank_prod]) (k.image f.continuous_of_finiteDimensional) (v.linear_image f) (n.image f) no
    rintro _ ⟨u,hu,rfl⟩ _ ⟨z,hz,rfl⟩
    rw [Submodule.mem_comap,← map_sub]
    have hw := sub _ (mr u hu z hz) _ hz
    rw [add_sub_cancel_left] at hw
    exact hw
  have incl : LinearMap.range m ≤ W := by
    rintro _ ⟨u,rfl⟩
    change u ∈ W.comap m
    rw [span]
    trivial
  have inj : Function.Injective m := by
    intro x y he
    have hi : Function.Injective i := fun x y h => by
      have ex : e (i x) = (0,x) := e.apply_symm_apply _
      have ey : e (i y) = (0,y) := e.apply_symm_apply _
      rw [h,ey] at ex
      exact (Prod.mk.inj ex).2.symm
    exact hi (jinj he)
  have sur : LinearMap.range m = W :=
    Submodule.eq_of_le_of_finrank_le incl (by
      rw [LinearMap.finrank_range_of_inj inj,d]; simp [finrank_prod])
  refine ⟨r,mix.summand a.compact a.convex k n,fun z => ⟨incl ⟨f z,rfl⟩,fun hz => ?_⟩⟩
  rw [← sur] at hz
  obtain ⟨u,hu⟩ := hz
  have eq : i u = z := jinj hu
  rw [← eq]
  apply e.injective
  rw [er,show e (i u) = (0,u) from e.apply_symm_apply _]

/-- Mixing by a retraction onto the intersection suffices. No
condition on the retraction outside the first summand is needed. -/
theorem translates_of_mixing {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Set E} {S : Submodule ℝ E} (n : P.Nonempty)
    {r : E →ₗ[ℝ] E} (mix : Mix r P) (into : ∀ x, r x ∈ directions P ⊓ S)
    (fix : ∀ x ∈ directions P ⊓ S, r x = x) : TranslatedSections P S := by
  obtain ⟨a,ha⟩ := n
  let W := (directions P ⊓ S : Submodule ℝ E)
  refine ⟨a,ha,fun x hx => ?_⟩
  let u : W := ⟨r (a-x),into _⟩
  refine ⟨u,Set.ext fun v => ⟨fun hv => ?_,?_⟩⟩
  · have h := mix (x+(v:E)) hv a ha
    refine ⟨u,rfl,v-u,?_,by change u+(v-u)=v; abel⟩
    change a + ((v:E)-r (a-x)) ∈ P
    change a + r (x + (v:E) - a) ∈ P at h
    rw [map_sub,map_add,fix _ v.property] at h
    rw [map_sub,show a + ((v:E)-(r a-r x)) = a+(r x+(v:E)-r a) by abel]
    exact h
  · rintro ⟨_,hu,w,hw,rfl⟩
    rw [mem_singleton_iff.mp hu]
    change x + (r (a-x) + (w:E)) ∈ P
    have h := mix (a+(w:E)) hw x hx
    rw [show a+(w:E)-x = a-x+(w:E) by abel,map_add,fix _ w.property] at h
    exact h

end Matheron.Boundary
