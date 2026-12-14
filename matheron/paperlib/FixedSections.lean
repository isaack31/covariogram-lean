import DirectCoordinates

open Set
open scoped Pointwise
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K L P Q : Set E} {S : Submodule ℝ E}

/-- Every nonempty section by a coset of S is a translate of one
centrally symmetric compact set. Its centre has been moved to zero. -/
def FixedSections (P : Set E) (S : Submodule ℝ E) : Prop :=
  ∃ C : Set E, 0 ∈ C ∧ IsCompact C ∧ -C = C ∧ C ⊆ S ∧
    ∀ x ∈ P, ∃ u : E, {z | z ∈ P ∧ z-x ∈ S} = {u} + C

/-- Each direction of a convex set is a rescaled secant. -/
theorem secant_of_directions (v : Convex ℝ P) (n : P.Nonempty) {x : E} (h : x ∈ directions P) :
    ∃ a : ℝ, 0 < a ∧ a • x ∈ P-P := by
  have zero : (0:E) ∈ P-P := by
    obtain ⟨z,hz⟩ := n
    exact ⟨z,hz,z,hz,sub_self _⟩
  unfold directions at h
  induction h using Submodule.span_induction with
  | mem x hx => exact ⟨1,by norm_num,by simpa using hx⟩
  | zero => exact ⟨1,by norm_num,by simpa using zero⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha,hx⟩ := hx
    obtain ⟨b,hb,hy⟩ := hy
    refine ⟨a*b/(a+b),by positivity,?_⟩
    have e := (v.sub v) hx hy (a := b/(a+b)) (b := a/(a+b))
      (by positivity) (by positivity) (by field_simp; ring)
    rw [smul_smul,smul_smul,show b/(a+b)*a = a*b/(a+b) by ring,
      show a/(a+b)*b = a*b/(a+b) by ring,← smul_add] at e
    exact e
  | smul r x _ hx =>
    obtain ⟨a,ha,hx⟩ := hx
    rcases lt_trichotomy r 0 with lt|rfl|gt
    · have nr := neg_pos.mpr lt
      refine ⟨a/(-r),div_pos ha nr,?_⟩
      have e := congrArg Neg.neg (div_mul_cancel₀ a nr.ne')
      rw [mul_neg,neg_neg] at e
      rw [smul_smul,e,neg_smul]
      simpa only [neg_sub] using Set.neg_mem_neg.mpr hx
    · exact ⟨1,by norm_num,by simpa using zero⟩
    · exact ⟨a/r,by positivity,by rw [smul_smul,div_mul_cancel₀ _ gt.ne'];exact hx⟩

/-- The translation vectors of congruent parallel sections form an
affine graph. The common section need not have a centre. -/
theorem section_graph (v : Convex ℝ P) {C : Set E} (c0 : 0 ∈ C)
    (compact : IsCompact C) (sub : C ⊆ S)
    (sections : ∀ x ∈ P, ∃ u : E, {z | z ∈ P ∧ z-x ∈ S} = {u} + C) :
    ∃ R : Set E, P = R+C ∧ Disjoint (directions R) S := by
  let R : Set E := {u | ∀ z ∈ C, u+z ∈ P}
  have vr : Convex ℝ R := by
    intro x hx y hy a b ha hb sum z hz
    have e := v (hx z hz) (hy z hz) ha hb sum
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,sum,one_smul] at e
    exact e
  have split : P = R+C := by
    ext x
    constructor
    · intro hx
      obtain ⟨u,hu⟩ := sections x hx
      have m : x ∈ ({u} : Set E)+C := by rw [← hu]; exact ⟨hx,by simp⟩
      obtain ⟨w,hw,z,hz,e⟩ := m
      rw [mem_singleton_iff.mp hw] at e
      refine ⟨u,?_,z,hz,e⟩
      intro a ha
      have j : u+a ∈ ({u} : Set E)+C := ⟨_,rfl,_,ha,rfl⟩
      rw [← hu] at j
      exact j.1
    · rintro ⟨u,hu,z,hz,rfl⟩
      exact hu z hz
  refine ⟨R,split,?_⟩
  have unique (x) (hx : x ∈ R) (y) (hy : y ∈ R) (h : x-y ∈ S) : x = y := by
    obtain ⟨u,hu⟩ := sections y (by simpa using hy 0 c0)
    have one (w) (hw : w ∈ R) (eq : w-y ∈ S) : w = u := by
      have incl : ({w} : Set E)+C ⊆ {u}+C := by
        rw [← hu]
        rintro _ ⟨a,ha,z,hz,rfl⟩
        rw [mem_singleton_iff.mp ha]
        refine ⟨hw z hz,?_⟩
        rw [show w+z-y = w-y+z by abel]
        exact S.add_mem eq (sub hz)
      exact mem_singleton_iff.mp (Fibre.cancel_subset isCompact_singleton
        (convex_singleton u) compact ⟨0,c0⟩ incl (mem_singleton _))
    exact (one x hx h).trans (one y hy (by simp)).symm
  rw [Submodule.disjoint_def]
  intro x hx sx
  by_cases n : R.Nonempty
  · obtain ⟨a,ha,u,hu,w,hw,e⟩ := secant_of_directions vr n hx
    change u-w = a • x at e
    have eq := unique u hu w hw (e.symm ▸ S.smul_mem a sx)
    rw [eq,sub_self] at e
    exact (smul_eq_zero.mp e.symm).resolve_left ha.ne'
  · simp [directions,Set.not_nonempty_iff_eq_empty.mp n] at hx
    exact hx

/-- The centres form an affine graph over the quotient. Absorb the
common section into the other summand and reflect that whole factor. -/
theorem Direct.of_fixedSections (hK : Body K) (sum : K = P+Q) (diff : L = P-Q)
    (v : Convex ℝ P) (f : FixedSections P (directions Q)) : Direct K L := by
  obtain ⟨C,c0,compact,sym,sub,sections⟩ := f
  obtain ⟨R,p,disj⟩ := section_graph v c0 compact sub sections
  rw [p,add_assoc] at sum
  have l : L = R-(C+Q) := by
    rw [diff,p,sub_eq_add_neg,sub_eq_add_neg,neg_add,sym,add_assoc]
  apply Direct.of_disjoint hK sum l
  apply disj.mono_right
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨a,ha,x,hx,rfl⟩,_,⟨b,hb,y,hy,rfl⟩,rfl⟩
  change a+x-(b+y) ∈ directions Q
  rw [show a+x-(b+y) = (a-b)+(x-y) by abel]
  exact (directions Q).add_mem ((directions Q).sub_mem (sub ha) (sub hb))
    (Submodule.subset_span ⟨x,hx,y,hy,rfl⟩)

theorem Direct.of_fixedSections_right (hK : Body K) (sum : K = P+Q) (diff : L = P-Q)
    (v : Convex ℝ Q) (f : FixedSections Q (directions P)) : Direct K L :=
  Direct.flip (Direct.of_fixedSections hK (sum.trans (add_comm _ _)) (by rw [diff,neg_sub]) v f)

end Matheron
