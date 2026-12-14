import IrreducibleSix
import PlaneTransforms

open Set
open scoped Pointwise Topology
noncomputable section
namespace Matheron
open Fibre
local notation "Plane" => ℝ × ℝ
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Set E} {S : Submodule ℝ E} {l : E →ₗ[ℝ] ℝ} {p : E →ₗ[ℝ] Plane} {r : E → ℝ}

/-- Up to translation the sections are M + r(x) • Q. A nondegenerate
parallelogram is one possible Q. The tested height must vary on Q. -/
def ScaledSections (P : Set E) (S : Submodule ℝ E) (l : E →ₗ[ℝ] ℝ) (r : E → ℝ) : Prop :=
  let W := directions P ⊓ S
  ∃ M Q : Set W, Convex ℝ Q ∧ (∃ u ∈ Q, ∃ v ∈ Q, l u ≠ l v) ∧
    ∀ x ∈ P, 0 ≤ r x ∧ ∃ c : W, sectionAt P W x = {c} + (M + r x • Q)

/-- No linearity assumption on the centres is needed for this test. -/
def Fibre.EqualSlices (A : Set (Plane × ℝ)) : Prop :=
  ∃ (f : Plane → ℝ) (I : Set ℝ), ∀ x z, (x,z) ∈ A ↔ x ∈ Prod.fst '' A ∧ z-f x ∈ I

private theorem projected_section (ker : LinearMap.ker p = S)
    (pr : Fibre.EqualSlices ((p.prod l) '' P)) :
    ∃ I : Set ℝ, ∀ x ∈ P, ∃ t : ℝ,
      (l.comp (directions P ⊓ S : Submodule ℝ E).subtype) ''
        sectionAt P (directions P ⊓ S) x = {t} + I := by
  obtain ⟨f,I,h⟩ := pr
  refine ⟨I,?_⟩
  intro x hx
  let W := directions P ⊓ S
  have b : p x ∈ Prod.fst '' ((p.prod l) '' P) := ⟨_,⟨x,hx,rfl⟩,rfl⟩
  refine ⟨f (p x)-l x,?_⟩
  ext z
  constructor
  · rintro ⟨u,hu,rfl⟩
    have e : p (u:E) = 0 := LinearMap.mem_ker.mp (ker.symm ▸ u.property.2)
    have m : (p x,l x+l (u:E)) ∈ (p.prod l) '' P :=
      ⟨x+(u:E),hu,Prod.ext (by simp [e]) (by simp)⟩
    refine ⟨_,rfl,_,((h _ _).mp m).2,?_⟩
    change f (p x)-l x+(l x+l (u:E)-f (p x)) = l (u:E)
    ring
  · rintro ⟨a,ha,y,hy,rfl⟩
    rw [mem_singleton_iff.mp ha]
    obtain ⟨u,hu,e⟩ := (h (p x) (y+f (p x))).mpr ⟨b,by simpa using hy⟩
    have hp : p u = p x := congrArg Prod.fst e
    have hl : l u = y+f (p x) := congrArg Prod.snd e
    have m : u-x ∈ S := by rw [← ker,LinearMap.mem_ker,map_sub,hp,sub_self]
    let w : W := ⟨u-x,Submodule.subset_span ⟨u,hu,x,hx,rfl⟩,m⟩
    refine ⟨w,show x+(u-x) ∈ P by simpa using hu,?_⟩
    change l (u-x) = f (p x)-l x+y
    rw [map_sub,hl]
    ring

private theorem scale_le {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {M Q : Set W} {u v : W} {z : W →ₗ[ℝ] ℝ} {a b s t : ℝ} {I : Set ℝ}
    (conv : Convex ℝ Q) (hu : u ∈ Q) (hv : v ∈ Q) (diff : z u ≠ z v)
    (ha : 0 ≤ a) (k : IsCompact I) (n : I.Nonempty)
    (h : z '' (M + a • Q) = {s} + I) (g : z '' (M + b • Q) = {t} + I) : b ≤ a := by
  by_contra! gt
  have e : b • Q = a • Q + (b-a) • Q := by
    rw [← conv.add_smul ha (sub_nonneg.mpr gt.le),add_sub_cancel]
  rw [e,← add_assoc,image_add,h,add_right_comm] at g
  have sub := cancel_subset isCompact_singleton (convex_singleton t) k n g.le
  have same (x) (hx : x ∈ Q) : s + (b-a)*z x = t := by
    have m : s + z ((b-a) • x) ∈ ({s} : Set ℝ) + z '' ((b-a) • Q) :=
      ⟨_,rfl,_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
    simpa using mem_singleton_iff.mp (sub m)
  exact diff (mul_left_cancel₀ (sub_pos.mpr gt).ne'
    (add_left_cancel ((same _ hu).trans (same _ hv).symm)))

variable [FiniteDimensional ℝ E]

theorem ScaledSections.constant_of_equalSlices (h : ScaledSections P S l r) (k : IsCompact P)
    (ker : LinearMap.ker p = S) (pr : Fibre.EqualSlices ((p.prod l) '' P)) :
    ∀ x ∈ P, ∀ y ∈ P, r x = r y := by
  obtain ⟨M,Q,v,⟨u,hu,w,hw,d⟩,rep⟩ := h
  obtain ⟨I,all⟩ := projected_section ker pr
  let W := directions P ⊓ S
  let z := l.comp W.subtype
  have formula (x) (hx : x ∈ P) : ∃ t : ℝ, z '' (M + r x • Q) = {t} + I := by
    obtain ⟨c,e⟩ := (rep x hx).2
    obtain ⟨a,g⟩ := all x hx
    change z '' sectionAt P W x = {a} + I at g
    rw [e,image_add,image_singleton] at g
    refine ⟨-z c + a,?_⟩
    rw [← singleton_add_singleton,add_assoc,← g,← add_assoc,singleton_add_singleton]
    simp
  have le (x) (hx : x ∈ P) (y) (hy : y ∈ P) : r y ≤ r x := by
    obtain ⟨a,g⟩ := all x hx
    have j : I = {-a} + z '' sectionAt P W x := by
      change z '' sectionAt P W x = {a} + I at g
      rw [g,← add_assoc,singleton_add_singleton]
      simp
    have ki : IsCompact I := by
      rw [j]
      exact isCompact_singleton.add ((section_compact k W x).image z.continuous_of_finiteDimensional)
    have ni : I.Nonempty := by
      rw [j]
      exact (singleton_nonempty _).add ((show (sectionAt P W x).Nonempty from
        ⟨0,by simpa [sectionAt] using hx⟩).image z)
    obtain ⟨_,ex⟩ := formula x hx
    obtain ⟨_,ey⟩ := formula y hy
    exact scale_le (z := z) v hu hw d (rep x hx).1 ki ni ex ey
  exact fun x hx y hy => le_antisymm (le y hy x hx) (le x hx y hy)

/-- A prism in one tested direction forces a constant scale, including
the case of a zero scale on an extreme section. -/
theorem ScaledSections.constant (h : ScaledSections P S l r) (k : IsCompact P)
    (ker : LinearMap.ker p = S) (pr : Prism ((p.prod l) '' P)) :
    ∀ x ∈ P, ∀ y ∈ P, r x = r y := by
  obtain ⟨f,I,_,test⟩ := pr
  exact h.constant_of_equalSlices k ker ⟨f,I,test⟩

omit [FiniteDimensional ℝ E] in
theorem ScaledSections.translates (h : ScaledSections P S l r) (n : P.Nonempty)
    (same : ∀ x ∈ P, ∀ y ∈ P, r x = r y) : TranslatedSections P S := by
  obtain ⟨M,Q,_,_,rep⟩ := h
  obtain ⟨a,ha⟩ := n
  obtain ⟨c,e⟩ := (rep a ha).2
  refine ⟨a,ha,?_⟩
  intro x hx
  obtain ⟨b,g⟩ := (rep x hx).2
  refine ⟨b-c,?_⟩
  rw [e,← add_assoc,singleton_add_singleton,sub_add_cancel,g,same x hx a ha]

end Matheron
