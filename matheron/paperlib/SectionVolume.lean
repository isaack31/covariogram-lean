import FixedSections
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Homothety

open Set MeasureTheory
open scoped Pointwise
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} {S : Submodule ℝ E} {a x : E}

/-- Translate the section through x back to its direction space. -/
def sectionAt (P : Set E) (S : Submodule ℝ E) (x : E) : Set S :=
  {u | x + (u : E) ∈ P}

omit [FiniteDimensional ℝ E] in
theorem section_mix (h : Convex ℝ P) {u v : S}
    (hu : u ∈ sectionAt P S a) (hv : v ∈ sectionAt P S x)
    {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (e : r+t = 1) :
    r • u + t • v ∈ sectionAt P S (r • a + t • x) := by
  change r • a + t • x + (r • (u : E) + t • (v : E)) ∈ P
  rw [add_add_add_comm,← smul_add,← smul_add]
  exact h hu hv hr ht e

omit [FiniteDimensional ℝ E] in
theorem section_convex (h : Convex ℝ P) (S : Submodule ℝ E) (x : E) :
    Convex ℝ (sectionAt P S x) := by
  intro u hu v hv r t hr ht e
  have y := section_mix h hu hv hr ht e
  rw [← add_smul,e,one_smul] at y
  exact y

theorem section_compact (k : IsCompact P) (S : Submodule ℝ E) (x : E) :
    IsCompact (sectionAt P S x) :=
  S.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage
    ((Homeomorph.addLeft x).isCompact_preimage.mpr k)

omit [FiniteDimensional ℝ E] in
theorem section_coset (P : Set E) (S : Submodule ℝ E) {y : E} (hy : y ∈ P) :
    {z | z ∈ P ∧ z-y ∈ S} = {y} + (directions P ⊓ S : Submodule ℝ E).subtype ''
      sectionAt P (directions P ⊓ S) y := by
  let W := directions P ⊓ S
  rw [singleton_add,image_image]
  ext z
  constructor
  · rintro ⟨hz,hzy⟩
    let t : W := ⟨z-y,Submodule.subset_span ⟨z,hz,y,hy,rfl⟩,hzy⟩
    have et : y + W.subtype t = z := by change y+(z-y) = z; abel
    exact ⟨t,show y+W.subtype t ∈ P from et.symm ▸ hz,et⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨ht,by rw [add_sub_cancel_left];exact t.property.2⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- Brunn–Minkowski equality in the direction space, followed by
cancellation of a common compact convex thickening. -/
theorem translates_of_midpoint (k : IsCompact P) (v : Convex ℝ P)
    {T : Set S} (c : IsCompact T) (w : Convex ℝ T) (n : T.Nonempty)
    (pos : volume (sectionAt P S a + T) ≠ 0)
    (edge : volume (sectionAt P S x + T) = volume (sectionAt P S a + T))
    (mid : volume (sectionAt P S ((1/2:ℝ) • a + (1/2:ℝ) • x) + T) ≤
      volume (sectionAt P S a + T)) : ∃ u : S, sectionAt P S x = {u} + sectionAt P S a := by
  let r : ℝ := 1/2
  have hr : 0 < r := by norm_num [r]
  have lt : r < 1 := by norm_num [r]
  have one : 1-r+r = 1 := sub_add_cancel _ _
  have sub : (1-r) • (sectionAt P S a + T) + r • (sectionAt P S x + T) ⊆
      sectionAt P S ((1-r) • a + r • x) + T := by
    rintro _ ⟨_,⟨_,⟨p,hp,q,hq,rfl⟩,rfl⟩,_,⟨_,⟨s,hs,t,ht,rfl⟩,rfl⟩,rfl⟩
    refine ⟨_,section_mix v hp hs (sub_nonneg.mpr lt.le) hr.le one,
      _,w hq ht (sub_nonneg.mpr lt.le) hr.le one,?_⟩
    change (1-r) • p + r • s + ((1-r) • q + r • t) = (1-r) • (p+q) + r • (s+t)
    rw [smul_add,smul_add,add_add_add_comm]
  have ka := section_compact k S a
  have kx := section_compact k S x
  have va := section_convex v S a
  have vx := section_convex v S x
  have bound := measure_mono (μ := volume) sub
  obtain ⟨u,hu⟩ := (va.add w).exists_eq_vadd_of_volume_le (ka.add c) pos (vx.add w)
    (kx.add c) (by rwa [edge]) hr lt (by
      rw [edge,← ENNReal.rpow_add _ _ pos (ka.add c).measure_lt_top.ne,one,ENNReal.rpow_one]
      exact bound.trans (by rw [show 1-r = 1/2 by norm_num [r]]; exact mid))
  have e : sectionAt P S x + T = ({u} + sectionAt P S a) + T := by
    rw [add_assoc,singleton_add]
    exact hu
  exact ⟨u,Subset.antisymm
    (Fibre.cancel_subset (isCompact_singleton.add ka) ((convex_singleton u).add va) c n e.le)
    (Fibre.cancel_subset kx vx c n e.ge)⟩

theorem translates_of_section_volume (k : IsCompact P) (v : Convex ℝ P) (ha : a ∈ P)
    {T : Set S} (c : IsCompact T) (w : Convex ℝ T) (n : T.Nonempty)
    (pos : volume (sectionAt P S a + T) ≠ 0)
    (same : ∀ y ∈ P, volume (sectionAt P S y + T) = volume (sectionAt P S a + T))
    (hx : x ∈ P) : ∃ u : S, sectionAt P S x = {u} + sectionAt P S a := by
  apply translates_of_midpoint k v c w n pos (same x hx)
  exact (same _ (v ha hx (by norm_num) (by norm_num) (by norm_num))).le

/-- A symmetric reference section and equal positive section volumes
after addition of the same compact convex set. Take T = {0} for raw
volumes. The measure is intrinsic to the common direction space. -/
def SectionVolumeTest (P : Set E) (S : Submodule ℝ E) : Prop :=
  let W := directions P ⊓ S
  ∃ a ∈ P, -sectionAt P W a = sectionAt P W a ∧
    ∃ T : Set W, IsCompact T ∧ Convex ℝ T ∧ T.Nonempty ∧ volume (sectionAt P W a + T) ≠ 0 ∧
      ∀ x ∈ P, volume (sectionAt P W x + T) = volume (sectionAt P W a + T)

theorem SectionVolumeTest.fixed (f : SectionVolumeTest P S) (k : IsCompact P)
    (v : Convex ℝ P) : FixedSections P S := by
  let W := directions P ⊓ S
  obtain ⟨b,hb,sym,T,c,w,n,pos,same⟩ := f
  refine ⟨W.subtype '' sectionAt P W b,?_,(section_compact k W b).image
    W.subtypeL.continuous,?_,?_,?_⟩
  · exact ⟨0,by simpa [sectionAt] using hb,rfl⟩
  · rw [← image_neg,sym]
  · rintro _ ⟨u,_,rfl⟩
    exact u.property.2
  intro y hy
  obtain ⟨u,hu⟩ := translates_of_section_volume k v hb c w n pos same hy
  refine ⟨y+u,?_⟩
  rw [section_coset P S hy,hu,image_add,image_singleton,← add_assoc,singleton_add_singleton]
  rfl

end Matheron
