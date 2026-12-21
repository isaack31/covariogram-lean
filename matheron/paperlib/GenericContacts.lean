import ContactFrame
import Mathlib.Topology.Baire.Lemmas

/-! Common exposed fibres in a residual set of unoriented directions.
Baire category supplies the uncountable set. Density on both half-charts
recovers the supporting inclusions required for all normals. -/
open Set Filter Matheron.Contact Matheron.Boundary
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.Liu

local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "Frame" => (E ≃L[ℝ] (X × Y))

theorem residual_uncountable {S : Set ℝ} (h : S ∈ residual ℝ) : ¬ S.Countable := by
  intro hc
  have off : (⋂ t ∈ S, ({t}ᶜ : Set ℝ)) ∈ residual ℝ :=
    (countable_bInter_mem hc).mpr fun t _ => residual_of_dense_open
      isOpen_compl_singleton (dense_compl_singleton _)
  obtain ⟨x,hx,out⟩ := (dense_of_mem_residual (inter_mem h off)).nonempty
  exact mem_iInter₂.mp out x hx rfl

theorem dense_normals {S : Set ℝ} (d : Dense S) {A : Set X}
    (h : ∀ r ∈ S, ∀ b : ℝ, b ≠ 0 → b • (unit2 0 + r • unit2 1) ∈ A) :
    Dense A := by
  have line (b : ℝ) (hb : b ≠ 0) (r : ℝ) : b • (unit2 0 + r • unit2 1) ∈ closure A := by
    let f := fun t : ℝ => b • (unit2 0 + t • unit2 1)
    have c : Continuous f := by unfold f; fun_prop
    have sub : S ⊆ f ⁻¹' closure A := fun t ht => subset_closure (h t ht b hb)
    exact closure_minimal sub (isClosed_closure.preimage c) (d r)
  intro x
  let g := fun t : ℝ => t • unit2 0 + x 1 • unit2 1
  have c : Continuous g := by unfold g; fun_prop
  have split : g (x 0) = x := by ext j; fin_cases j <;> simp [g,unit2]
  rw [← split]
  refine closure_minimal ?_ (isClosed_closure.preimage c) ((dense_compl_singleton (0:ℝ)) (x 0))
  intro b hb
  have ne : b ≠ 0 := hb
  have q := line b ne (x 1 / b)
  rw [smul_add,smul_smul,mul_div_cancel₀ _ ne] at q
  exact q

def StrictCopy (J : Set (X × Y)) (T : Set Y) (a : X) : Prop :=
  ∃ (x : X) (s : Y), x ∈ Prod.fst '' J ∧
    (∀ y ∈ Prod.fst '' J, ⟪a,x⟫ ≤ ⟪a,y⟫ → y = x) ∧
    sec4 J x = (fun t => t-s) '' T

def GenericCopies (J : Set (X × Y)) (T : Set Y) : Prop :=
  ∃ S ∈ residual ℝ, ∀ r ∈ S, ∀ b : ℝ, b ≠ 0 →
    StrictCopy J T (b • (unit2 0 + r • unit2 1))

variable {J B : Set (X × Y)} {T : Set Y}

theorem GenericCopies.contacts (h : GenericCopies J T) (k : IsCompact J) :
    TemplateHits J T ∧ ExposedCopies J T := by
  obtain ⟨S,hs,copies⟩ := h
  constructor
  · apply dense_normals (dense_of_mem_residual hs)
    intro r hr b hb
    obtain ⟨x,s,hx,face,copy⟩ := copies r hr b hb
    refine ⟨x,?_,s,copy.ge⟩
    intro y hy
    by_contra! less
    exact less.ne (congrArg (fun w => ⟪b • (unit2 0 + r • unit2 1),w⟫)
      (face y hy less.le)).symm
  · intro count
    apply residual_uncountable hs
    apply count.mono
    intro r hr
    have q := copies r hr 1 one_ne_zero
    rw [one_smul] at q
    obtain ⟨x,s,hx,face,copy⟩ := q
    refine ⟨x,s,hx,?_,copy⟩
    intro y hy eq
    apply face y hy
    rw [eq]
    let a := unit2 0 + r • unit2 1
    have c : Continuous (fun u : X => ⟪a,u-0⟫) := by fun_prop
    apply le_csSup ((k.image continuous_fst).image c).bddAbove
    exact ⟨x,hx,by simp [a]⟩

theorem StrictCopy.vertical (h : StrictCopy J R u)
    {c : X} (vert : ∀ p ∈ B, p.1 = c) (ne : B.Nonempty) :
    StrictCopy (J+B) (R + Prod.snd '' B) u := by
  obtain ⟨x,s,⟨p,hp,rfl⟩,face,copy⟩ := h
  obtain ⟨v,hv⟩ := ne
  refine ⟨p.1+c,s,⟨p+v,⟨p,hp,v,hv,rfl⟩,by simp [vert v hv]⟩,?_,
    sec4_vertical_copy vert copy⟩
  rintro _ ⟨_,⟨u,hu,w,hw,rfl⟩,rfl⟩ le
  simp only [Prod.fst_add,vert w hw,inner_add_right,add_le_add_iff_right] at le ⊢
  rw [face u.1 ⟨u,hu,rfl⟩ le]

theorem GenericCopies.vertical (h : GenericCopies J T)
    {c : X} (vert : ∀ p ∈ B, p.1 = c) (ne : B.Nonempty) :
    GenericCopies (J+B) (T + Prod.snd '' B) := by
  obtain ⟨S,hs,copies⟩ := h
  refine ⟨S,hs,?_⟩
  intro r hr b hb
  exact (copies r hr b hb).vertical vert ne


variable {K P Q : Set E}

/-- In a frame with vertical kernel dir P, projecting P onto the
second factor gives a full-dimensional body, even if P is translated. -/
theorem vertical_body (e : Frame) (ker : ∀ x : E, (e x).1 = 0 ↔ x ∈ directions P)
    (k : IsCompact P) (v : Convex ℝ P) (n : P.Nonempty) :
    Body (Prod.snd '' (e '' P)) := by
  let m := (LinearMap.snd ℝ X Y).comp e.toLinearEquiv.toLinearMap
  rw [image_image]
  change Body (m '' P)
  refine ⟨v.linear_image m,k.image m.continuous_of_finiteDimensional,?_⟩
  rw [(v.linear_image m).interior_nonempty_iff_affineSpan_eq_top]
  have hn : (affineSpan ℝ (m '' P) : Set Y).Nonempty :=
    (n.image m).mono (subset_affineSpan ℝ _)
  rw [← AffineSubspace.direction_eq_top_iff_of_nonempty hn,direction_affineSpan]
  have incl : directions P ≤ (vectorSpan ℝ (m '' P)).comap m := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_comap,map_sub]
    exact vsub_mem_vectorSpan ℝ (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  apply top_unique
  intro w _
  have mem : e.symm (0,w) ∈ directions P := (ker _).mp (by simp)
  have he : m (e.symm (0,w)) = w := by simp [m]
  rw [← he]
  exact incl mem

theorem GenericCopies.minimum {a : C(E,ℝ)} (hK : Body K) (e : Frame)
    (ker : ∀ x : E, (e x).1 = 0 ↔ x ∈ directions (summand a))
    (sum : K = Q + summand a) (k : IsCompact (summand a)) (v : Convex ℝ (summand a))
    (kt : IsCompact T) (vt : Convex ℝ T) (nt : T.Nonempty)
    (h : GenericCopies (e '' Q) T) : MinimumContacts K (horizontal a) := by
  obtain ⟨u,hu⟩ := hK.full.mono interior_subset
  rw [sum] at hu
  obtain ⟨_,_,p,hp,_⟩ := hu
  have B := vertical_body e ker k v ⟨p,hp⟩
  have vert : ∀ w ∈ e '' summand a, w.1 = (e p).1 := by
    rintro _ ⟨x,hx,rfl⟩
    have mem : x-p ∈ directions (summand a) := Submodule.subset_span ⟨x,hx,p,hp,rfl⟩
    have eq := (ker _).mpr mem
    rwa [map_sub,Prod.fst_sub,sub_eq_zero] at eq
  have copies : GenericCopies (e '' K) (T + Prod.snd '' (e '' summand a)) := by
    rw [sum,show e '' (Q + summand a) = e '' Q + e '' summand a by
      ext w
      constructor
      · rintro ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
        exact ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,(map_add e x y).symm⟩
      · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
        exact ⟨x+y,⟨x,hx,y,hy,rfl⟩,map_add e x y⟩]
    exact h.vertical vert ⟨e p,p,hp,rfl⟩
  have body : Body (T + Prod.snd '' (e '' summand a)) := by
    refine ⟨vt.add B.convex,kt.add B.compact,?_⟩
    obtain ⟨t,ht⟩ := nt
    apply (B.full.image (Homeomorph.addLeft t)).mono
    rw [(Homeomorph.addLeft t).image_interior]
    exact interior_mono (by rintro _ ⟨w,hw,rfl⟩; exact ⟨t,ht,w,hw,rfl⟩)
  obtain ⟨hits,many⟩ := copies.contacts (hK.compact.image e.continuous)
  exact minimum_of_hits hK e ker body hits many

end Matheron.Liu
