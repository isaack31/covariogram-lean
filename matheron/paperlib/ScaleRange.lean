import SquareProfile
import ScaledSections

open Set
open scoped Pointwise Classical
noncomputable section
namespace Matheron.Fibre.Modes.Profile
variable {P : Profile} {A : Set (Base × ℝ)} {h : ℝ}

private theorem projection (H : P.Intervals A h) (hh : 0 ≤ h) :
    Prod.fst '' A = P.D := by
  ext x
  constructor
  · rintro ⟨⟨y,z⟩,hy,e⟩
    change y = x at e
    subst y
    change z ∈ slice A x at hy
    by_contra hx
    simp [H x,hx] at hy
  · intro hx
    refine ⟨(x,P.c x),?_,rfl⟩
    change P.c x ∈ slice A x
    have := P.pos x hx
    simp only [H x,hx,ite_true,mem_Icc]
    constructor <;> linarith

private theorem on_interior (P : Profile) (v : Convex ℝ P.D) (n : ¬ Varies P.D P.r)
    {x y : Base} (hx : x ∈ interior P.D) (hy : y ∈ interior P.D) : P.r x = P.r y := by
  have cmp (a b) (ha : a ∈ interior P.D) (hb : b ∈ interior P.D) : P.r b ≤ P.r a := by
    by_contra! h
    obtain ⟨w,hw,j⟩ := exists_between h
    have cr : ContinuousOn P.r (interior P.D) := fun z hz => (P.cr z hz).continuousWithinAt
    obtain ⟨z,hz,hz'⟩ := v.interior.isPreconnected.intermediate_value ha hb cr ⟨hw.le,j.le⟩
    exact n ⟨a,ha,b,hb,z,hz,h.ne,by rw [hz'];exact hw.ne,by rw [hz'];exact j.ne'⟩
  exact le_antisymm (cmp y x hy hx) (cmp x y hx hy)

/-- If an interval width is fixed in the interior, compactness stops it
shrinking at the boundary, and convexity stops it jumping upwards. -/
theorem equalSlices_of_not_varies (a : Source A) (H : P.Intervals A h)
    (hh : 0 ≤ h) (n : ¬ Varies P.D P.r) : EqualSlices A := by
  have proj := projection H hh
  have v : Convex ℝ P.D := by rw [← proj]; exact a.convex.linear_image (LinearMap.fst ℝ Base ℝ)
  have f := a.full
  rw [proj] at f
  obtain ⟨y,hy⟩ := f
  let d := h + 2 * P.r y
  let lo (x) := P.c x - h - 2*P.r x
  let hi (x) := P.c x + h + 2*P.r x
  have interval (x) (hx : x ∈ P.D) (z) :
      (x,z) ∈ A ↔ lo x ≤ z ∧ z ≤ hi x := by
    change z ∈ slice A x ↔ _
    simp only [H x,hx,ite_true,mem_Icc,lo,hi]
  have ends (x) (hx : x ∈ P.D) : (x,lo x) ∈ A ∧ (x,hi x) ∈ A := by
    have := P.pos x hx
    rw [interval x hx,interval x hx]
    dsimp only [lo,hi]
    exact ⟨⟨le_rfl,by linarith⟩,by linarith,le_rfl⟩
  let B := A ∩ (fun w : Base × ℝ => (w.1,w.2+2*d)) ⁻¹' A
  have compact : IsCompact B := a.compact.inter_right
    (a.compact.isClosed.preimage (by fun_prop))
  have sub : interior P.D ⊆ Prod.fst '' B := by
    intro x hx
    obtain ⟨u,w⟩ := ends x (interior_subset hx)
    refine ⟨(x,lo x),⟨u,?_⟩,rfl⟩
    change (x,lo x + 2*d) ∈ A
    have eq : lo x + 2*d = hi x := by
      unfold lo hi d
      rw [on_interior P v n hx hy]
      ring
    rwa [eq]
  have all := closure_minimal sub (compact.image continuous_fst).isClosed
  rw [v.closure_interior_eq_closure_of_nonempty_interior ⟨_,hy⟩] at all
  have same (x) (hx : x ∈ P.D) : P.r x = P.r y := by
    obtain ⟨⟨w,s⟩,⟨hs,ht⟩,e⟩ := all (subset_closure hx)
    change w = x at e
    subst w
    have b := (interval x hx s).mp hs
    have c := (interval x hx (s+2*d)).mp ht
    let m := (1/2:ℝ) • x + (1/2:ℝ) • y
    have hm : m ∈ interior P.D := v.combo_self_interior_mem_interior hx hy
      (by norm_num) (by norm_num) (by norm_num)
    have mid (u w) (i : (x,u) ∈ A) (j : (y,w) ∈ A) :
        (m,(1/2:ℝ)*u + (1/2:ℝ)*w) ∈ A :=
      a.convex i j (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    obtain ⟨il,iu⟩ := ends x hx
    obtain ⟨jl,ju⟩ := ends y (interior_subset hy)
    have l := ((interval m (interior_subset hm) _).mp (mid _ _ il jl)).1
    have r := ((interval m (interior_subset hm) _).mp (mid _ _ iu ju)).2
    have e := on_interior P v n hm hy
    dsimp only [lo,hi,d] at l r b c
    linarith
  refine ⟨P.c,Icc (-d) d,?_⟩
  intro x z
  rw [proj]
  by_cases hx : x ∈ P.D
  · rw [interval x hx,mem_Icc]
    dsimp only [lo,hi,d]
    rw [same _ hx]
    constructor
    · rintro ⟨u,w⟩
      exact ⟨hx,by linarith,by linarith⟩
    · rintro ⟨_,u,w⟩
      exact ⟨by linarith,by linarith⟩
  · change z ∈ slice A x ↔ _
    simp [H x,hx]

end Matheron.Fibre.Modes.Profile
