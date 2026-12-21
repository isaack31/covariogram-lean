import DifferenceProduct

open Set Module MeasureTheory
open scoped Pointwise
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K P Q : Set E} {S : Submodule ℝ E}

/-- All nonempty parallel sections are translates, in the intrinsic
direction space of the section. No symmetry is required. -/
def TranslatedSections (P : Set E) (S : Submodule ℝ E) : Prop :=
  let W := directions P ⊓ S
  ∃ a ∈ P, ∀ x ∈ P, ∃ u : W, sectionAt P W x = {u} + sectionAt P W a

/-- A nontrivial product is detected even if a different decomposition
was used initially. The second summand can be a singleton. -/
theorem Splits.of_sum (hK : Body K) (sum : K = P+Q)
    (q : directions Q ≤ S) (d : Disjoint (directions P) S) (nz : S ≠ ⊥) (nt : S ≠ ⊤) :
    Splits K := by
  have full : directions P ⊔ S = ⊤ :=
    top_unique ((directions_sup_of_sum hK sum).ge.trans (sup_le_sup_left q _))
  have comp : IsCompl (directions P) S := ⟨d,codisjoint_iff.mpr full⟩
  let r := (directions P).projection S comp
  have fix {x} (hx : x ∈ directions P) : r x = x :=
    Submodule.projection_apply_of_mem_left comp hx
  have kill {x} (hx : x ∈ S) : r x = 0 :=
    Submodule.projection_apply_of_mem_right comp hx
  refine ⟨r,fun x => DFunLike.congr_fun (Submodule.isIdempotentElem_projection comp).eq x,
    ?_,?_,?_⟩
  · intro z
    have le : directions P ≤ S := by
      intro x hx
      rw [← fix hx,z,LinearMap.zero_apply]
      exact S.zero_mem
    exact nt ((sup_eq_right.mpr le).symm.trans full)
  · intro id
    apply nz
    apply le_bot_iff.mp
    intro x hx
    exact (show x = 0 by simpa [id] using kill hx)
  rw [sum]
  rintro _ ⟨x,hx,y,hy,rfl⟩ _ ⟨u,hu,v,hv,rfl⟩
  refine ⟨x,hx,v,hv,?_⟩
  change x+v = u+v+r (x+y-(u+v))
  rw [show x+y-(u+v) = (x-u)+(y-v) by abel,map_add,
    fix (Submodule.subset_span ⟨x,hx,u,hu,rfl⟩),kill (q (Submodule.subset_span ⟨y,hy,v,hv,rfl⟩))]
  rw [add_zero,add_right_comm,add_comm u,sub_add_cancel]

theorem Splits.of_copies (hK : Body K) (sum : K = P+Q) (q : directions Q ≤ S)
    (v : Convex ℝ P) (nz : S ≠ ⊥) (nt : S ≠ ⊤) {C : Set E} (c0 : 0 ∈ C)
    (kc : IsCompact C) (sub : C ⊆ S)
    (tr : ∀ x ∈ P, ∃ t, {z | z ∈ P ∧ z-x ∈ S} = {t} + C) : Splits K := by
  obtain ⟨R,p,d⟩ := section_graph v c0 kc sub tr
  rw [p,add_assoc] at sum
  apply Splits.of_sum hK sum _ d nz nt
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨a,ha,x,hx,rfl⟩,_,⟨b,hb,y,hy,rfl⟩,rfl⟩
  change a+x-(b+y) ∈ S
  rw [show a+x-(b+y) = (a-b)+(x-y) by abel]
  exact S.add_mem (S.sub_mem (sub ha) (sub hb)) (q (Submodule.subset_span ⟨x,hx,y,hy,rfl⟩))

variable [FiniteDimensional ℝ E]

theorem TranslatedSections.splits (f : TranslatedSections P S)
    (hK : Body K) (sum : K = P+Q) (q : directions Q ≤ S)
    (k : IsCompact P) (v : Convex ℝ P) (nz : S ≠ ⊥) (nt : S ≠ ⊤) : Splits K := by
  let W := directions P ⊓ S
  obtain ⟨a,ha,all⟩ := f
  let C := W.subtype '' sectionAt P W a
  have sub : C ⊆ S := by rintro _ ⟨u,_,rfl⟩; exact u.property.2
  have c0 : 0 ∈ C := ⟨0,by simpa [sectionAt] using ha,rfl⟩
  have kc := (section_compact k W a).image W.subtypeL.continuous
  have tr (x) (hx : x ∈ P) : ∃ t, {z | z ∈ P ∧ z-x ∈ S} = {t} + C := by
    obtain ⟨u,hu⟩ := all x hx
    refine ⟨x+u,?_⟩
    rw [section_coset P S hx,hu,image_add,image_singleton,← add_assoc,singleton_add_singleton]
    rfl
  exact Splits.of_copies hK sum q v nz nt c0 kc sub tr

variable [MeasurableSpace E] [BorelSpace E]

/-- The thickening may be a point, provided the common volume is positive. -/
def UniformVolume (P : Set E) (S : Submodule ℝ E) : Prop :=
  let W := directions P ⊓ S
  ∃ a ∈ P, ∃ T : Set W, IsCompact T ∧ Convex ℝ T ∧ T.Nonempty ∧
    volume (sectionAt P W a + T) ≠ 0 ∧
    ∀ x ∈ P, volume (sectionAt P W x + T) = volume (sectionAt P W a + T)

theorem UniformVolume.translates (f : UniformVolume P S) (k : IsCompact P)
    (v : Convex ℝ P) : TranslatedSections P S := by
  obtain ⟨a,ha,T,c,w,n,pos,same⟩ := f
  exact ⟨a,ha,fun _ hx => translates_of_section_volume k v ha c w n pos same hx⟩

theorem UniformVolume.splits (f : UniformVolume K S)
    (hK : Body K) (nz : S ≠ ⊥) (nt : S ≠ ⊤) : Splits K := by
  have q : directions ({0} : Set E) ≤ S := by
    rw [directions,Submodule.span_le]
    rintro _ ⟨_,rfl,_,rfl,rfl⟩
    simp
  exact (f.translates hK.compact hK.convex).splits hK (show K = K + {0} by simp)
    q hK.compact hK.convex nz nt

end Matheron
