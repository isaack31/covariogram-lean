import MomentKernel
import SquareRegularity

open Set Module
open scoped Pointwise Classical
noncomputable section
namespace Matheron.Fibre.Modes
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {P Q : Set E₆} {p q z : E₆ →ₗ[ℝ] Base} {C : Set Base} {r : Base → ℝ} {a : ℝ}

/-- The coordinate height of the centre is affine on the base.
The other coordinate of the centre is unrestricted. -/
def AffineCopies (P : Set E₆) (p z : E₆ →ₗ[ℝ] Base) (C : Set Base) (r : Base → ℝ) :=
  Shape C ∧ ∃ (f : Base →ₗ[ℝ] ℝ) (a : ℝ), ∀ x ∈ p '' P, 0 ≤ r x ∧
    ∃ d : Base, height d = f x + a ∧ planeSection P p z x = {d} + r x • C

structure Copies (P : Set E₆) (p z : E₆ →ₗ[ℝ] Base) (C : Set Base) (a : ℝ) where
  shape : Shape C
  data : Profile
  centre : data.c = fun _ => a
  base : p '' P = data.D
  sections : ∀ x ∈ data.D, ∃ d : Base, height d = a ∧
    planeSection P p z x = {d} + data.r x • C

theorem height_section (c : Shape C) {x : Base} {d : Base} {t : ℝ} (ht : 0 ≤ t)
    (hd : height d = a) (h : planeSection P p z x = {d} + t • C) :
    height '' planeSection P p z x = Icc (a - 2*t) (a + 2*t) := by
  rw [h,image_add,image_singleton,hd,image_smul_set,c.range]
  have e : t • Icc (-2:ℝ) 2 = Icc (-(2*t)) (2*t) := by
    rcases ht.eq_or_lt with l|l
    · subst t
      rw [zero_smul_set (nonempty_Icc.mpr (by norm_num))]
      simp
      rfl
    rw [LinearOrderedField.smul_Icc l]
    simp [mul_comm]
  rw [e, ← Icc_self a, Icc_add_Icc le_rfl (by linarith)]
  simp [sub_eq_add_neg]

theorem Copies.intervals (F : Copies P p z C a) :
    F.data.Intervals ((p.prod (height.comp z)) '' P) 0 := by
  apply intervals_of_height F.base
  intro x hx
  obtain ⟨d,h,j⟩ := F.sections _ hx
  simpa [F.centre] using height_section F.shape (F.data.pos _ hx) h j

theorem make_copies (k : IsCompact P) (v : Convex ℝ P) (c : Shape C)
    (h : ∀ x ∈ p '' P, 0 ≤ r x ∧ ∃ d : Base, height d = a ∧
      planeSection P p z x = {d} + r x • C) :
    ∃ F : Copies P p z C a, ∀ x ∈ F.data.D, F.data.r x = r x := by
  let D := p '' P
  let l := height.comp z
  let g (x) := if x ∈ D then a + 2*r x else 0
  have peak (x) (hx : x ∈ D) : Peak P p l x (g x) := by
    obtain ⟨pos,d,u,j⟩ := h x hx
    have e := height_section c pos u j
    have up : a+2*r x ∈ height '' planeSection P p z x := by
      rw [e]
      exact right_mem_Icc.mpr (by linarith)
    obtain ⟨_,⟨y,⟨hy,py⟩,rfl⟩,ey⟩ := up
    simp only [g,hx,ite_true]
    refine ⟨⟨y,hy,py,ey⟩,?_⟩
    intro w hw eq
    exact (show height (z w) ∈ Icc (a-2*r x) (a+2*r x) from e ▸
      mem_image_of_mem height (show z w ∈ planeSection P p z x from ⟨w,⟨hw,eq⟩,rfl⟩)).2
  obtain ⟨m,ct⟩ := peak_regular (D := D) k v rfl peak (by intro x hx;simp [g,hx])
  let t (x) := (g x - a)/2
  have ht (x) (hx : x ∈ D) : t x = r x := by simp only [t,g,hx,ite_true];ring
  have b : ∃ S : Set Base, IsCompact S ∧ ∀ x ∈ D, (a,t x) ∈ S := by
    let j (u : E₆) := (a,(l u-a)/2)
    refine ⟨j '' P,k.image (by unfold j;fun_prop),?_⟩
    intro x hx
    obtain ⟨u,hu,_,pu⟩ := (peak x hx).1
    exact ⟨u,hu,by simp [j,t,pu]⟩
  let F : Profile := ⟨D,k.image p.continuous_of_finiteDimensional,fun _ => a,t,
    fun x hx => (ht x hx).symm ▸ (h x hx).1,by unfold t;fun_prop,b,
    fun _ _ => continuousAt_const,fun x hx => by have := ct x hx;unfold t;fun_prop⟩
  refine ⟨⟨c,F,rfl,rfl,?_⟩,ht⟩
  intro x hx
  obtain ⟨d,j,e⟩ := (h x hx).2
  exact ⟨d,j,by change _ = {d} + t x • C;rw [ht x hx,e]⟩

def Copies.neg (F : Copies P p z C a) : Copies (-P) p z C (-a) where
  shape := F.shape
  data := F.data.opp
  centre := by funext x;simp [Profile.opp,F.centre]
  base := by rw [image_neg,F.base];rfl
  sections := by
    intro x hx
    obtain ⟨d,h,e⟩ := F.sections (-x) hx
    refine ⟨-d,by rw [map_neg,h],?_⟩
    rw [planeSection_neg,e,neg_add,← smul_set_neg,F.shape.sym,neg_singleton]
    rfl

theorem Copies.scaled {S : Submodule ℝ E₆} (F : Copies P p z C a) (ker : LinearMap.ker p = S)
    (d : finrank ℝ (directions P ⊓ S : Submodule ℝ E₆) = 2)
    (inj : Function.Injective (z.comp (directions P ⊓ S : Submodule ℝ E₆).subtype)) :
    ScaledSections P S (height.comp z) (fun x => F.data.r (p x)) := by
  let W := directions P ⊓ S
  let R : W ≃ₗ[ℝ] Base := LinearEquiv.ofInjectiveOfFinrankEq (z.comp W.subtype) inj
    (by simpa [Base,finrank_prod] using d)
  have witness (t : ℝ) (ht : t ∈ Icc (-2:ℝ) 2) :
      ∃ w ∈ R.symm '' C, height (z (w : E₆)) = t := by
    obtain ⟨y,hy,e⟩ := (show t ∈ height '' C from F.shape.range.symm ▸ ht)
    exact ⟨_,mem_image_of_mem R.symm hy,(congrArg height (R.apply_symm_apply y)).trans e⟩
  obtain ⟨u,hu,low⟩ := witness (-2) (by norm_num)
  obtain ⟨v,hv,high⟩ := witness 2 (by norm_num)
  have ne : height (z (u : E₆)) ≠ height (z (v : E₆)) := by rw [low,high];norm_num
  refine ⟨0,R.symm '' C,F.shape.convex.linear_image R.symm.toLinearMap,⟨u,hu,v,hv,ne⟩,?_⟩
  intro x hx
  have xp : p x ∈ F.data.D := F.base ▸ mem_image_of_mem p hx
  obtain ⟨w,_,e⟩ := F.sections (p x) xp
  refine ⟨F.data.pos _ xp,R.symm (-z x+w),?_⟩
  have eq : R '' sectionAt P W x = {-z x} + planeSection P p z (p x) :=
    sectionAt_chart ker hx z
  rw [e,← add_assoc,singleton_add_singleton] at eq
  have j := congrArg (fun U : Set Base => R.symm '' U) eq
  have back : R.symm '' (R '' sectionAt P W x) = sectionAt P W x :=
    R.toEquiv.symm_image_image _
  simpa only [back,image_add,image_singleton,image_smul_set,zero_add] using j

/-- Subtract one horizontal linear functional from the height coordinate. -/
def shear (z : E₆ →ₗ[ℝ] Base) (l : E₆ →ₗ[ℝ] ℝ) :=
  z - (LinearMap.inl ℝ ℝ ℝ).comp l

theorem shear_copies (k : IsCompact P) (v : Convex ℝ P) (c : Shape C)
    (f : Base →ₗ[ℝ] ℝ) (l : E₆ →ₗ[ℝ] ℝ) (b : ℝ)
    (shift : ∀ u ∈ P, l u = f (p u) + b)
    (h : ∀ x ∈ p '' P, 0 ≤ r x ∧ ∃ d : Base, height d = f x + a ∧
      planeSection P p z x = {d} + r x • C) :
    ∃ F : Copies P p (shear z l) C (a-b), ∀ x ∈ F.data.D, F.data.r x = r x := by
  refine make_copies k v c ?_
  intro x hx
  obtain ⟨pos,d,hd,j⟩ := h x hx
  let t : Base := (f x+b,0)
  have eq : planeSection P p (shear z l) x = {-t} + planeSection P p z x := by
    have e (u) (hu : u ∈ P) (pu : p u = x) : shear z l u = -t + z u := by
      change z u - (l u,0) = _
      rw [shift u hu,pu,sub_eq_neg_add]
    rw [singleton_add]
    ext w
    constructor
    · rintro ⟨u,⟨hu,pu⟩,rfl⟩
      exact ⟨z u,⟨u,⟨hu,pu⟩,rfl⟩,(e u hu pu).symm⟩
    · rintro ⟨_,⟨u,⟨hu,pu⟩,rfl⟩,rfl⟩
      exact ⟨u,⟨hu,pu⟩,e u hu pu⟩
  refine ⟨pos,-t+d,?_,by rw [eq,j,← add_assoc,singleton_add_singleton]⟩
  rw [map_add,map_neg,hd,show height t = f x+b+0 from rfl]
  ring

end Matheron.Fibre.Modes
