import SquareFamilies
import Mathlib.Analysis.Convex.Continuous

open Set Module
open scoped Pointwise Classical
noncomputable section
namespace Matheron.Fibre.Modes
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {P : Set E₆} {p z : E₆ →ₗ[ℝ] Base} {D : Set Base}

/-- A geometric condition with no regularity assumption on the
translation vectors or on the scale function. -/
def Parallel (P : Set E₆) (p z : E₆ →ₗ[ℝ] Base) (r : Base → ℝ) : Prop :=
  ∃ M : Set Base, IsCompact M ∧ Convex ℝ M ∧ M.Nonempty ∧ -M = M ∧
    ∀ x ∈ p '' P, 0 ≤ r x ∧ ∃ d : Base, planeSection P p z x = {d} + (M + box (r x))

def Peak (P : Set E₆) (p : E₆ →ₗ[ℝ] Base) (l : E₆ →ₗ[ℝ] ℝ)
    (x : Base) (a : ℝ) :=
  (∃ u ∈ P, p u = x ∧ l u = a) ∧ ∀ u ∈ P, p u = x → l u ≤ a

theorem peak_regular (k : IsCompact P) (v : Convex ℝ P) (base : p '' P = D)
    {l : E₆ →ₗ[ℝ] ℝ} {a : Base → ℝ} (test : ∀ x ∈ D, Peak P p l x (a x))
    (off : ∀ x ∉ D, a x = 0) :
    Measurable a ∧ ∀ x ∈ interior D, ContinuousAt a x := by
  constructor
  · apply measurable_of_Ici
    intro b
    have e : a ⁻¹' Ici b = p '' (P ∩ l ⁻¹' Ici b) ∪
        (if b ≤ 0 then Dᶜ else ∅) := by
      ext x
      change b ≤ a x ↔ _
      by_cases hx : x ∈ D
      · simp only [mem_union]
        constructor
        · intro h
          obtain ⟨u,hu,px,eq⟩ := (test x hx).1
          exact .inl ⟨u,⟨hu,show b ≤ l u by rwa [eq]⟩,px⟩
        · rintro (⟨u,⟨hu,bu⟩,ex⟩|t)
          · exact le_trans (show b ≤ l u from bu) ((test x hx).2 u hu ex)
          · split at t <;> simp [hx] at t
      · have n : x ∉ p '' (P ∩ l ⁻¹' Ici b) := by
          rintro ⟨u,hu,ex⟩
          exact hx (base ▸ ⟨u,hu.1,ex⟩)
        rw [off x hx]
        split <;> simp_all only [mem_union,mem_compl_iff,not_false_eq_true,
          notMem_empty,or_false,or_true]
    rw [e]
    have kd := (k.image p.continuous_of_finiteDimensional).measurableSet
    rw [base] at kd
    exact ((k.inter_right (isClosed_Ici.preimage l.continuous_of_finiteDimensional)).image
      p.continuous_of_finiteDimensional).measurableSet.union (by split;exact kd.compl;exact MeasurableSet.empty)
  · have c : ConcaveOn ℝ D a := by
      refine ⟨base ▸ v.linear_image p,?_⟩
      intro x hx y hy s t hs ht st
      obtain ⟨u,hu,pu,lu⟩ := (test x hx).1
      obtain ⟨w,hw,pw,lw⟩ := (test y hy).1
      have m := v hu hw hs ht st
      have e : p (s • u + t • w) = s • x + t • y := by simp [pu,pw]
      have h := (test _ (base ▸ mem_image_of_mem p m)).2 _ m rfl
      rwa [e,map_add,map_smul,map_smul,lu,lw] at h
    exact fun x hx => (c.continuousOn_interior x hx).continuousAt (isOpen_interior.mem_nhds hx)

private theorem extrema {M : Set Base} (k : IsCompact M) (v : Convex ℝ M) (n : M.Nonempty) (s : -M = M)
    {r : Base → ℝ} (pos : ∀ x ∈ p '' P, 0 ≤ r x) (d : Base → Base)
    (sec : ∀ x ∈ p '' P, planeSection P p z x = {d x} + (M + box (r x))) :
    ∃ h : ℝ, ∀ x ∈ p '' P,
      Peak P p (height.comp z) x (height (d x) + h + 2*r x) ∧
      Peak P p (-(height.comp z)) x (-height (d x) + h + 2*r x) := by
  obtain ⟨h,hh,range⟩ := height_boxes k v n s
  refine ⟨h, fun x hx => ?_⟩
  have hr := pos x hx
  have e := range (d x) (r x) hr
  rw [← sec x hx] at e
  have up : height (d x) + h + 2*r x ∈ height '' planeSection P p z x := by
    rw [e]; exact right_mem_Icc.mpr (by linarith)
  have dn : height (d x) - h - 2*r x ∈ height '' planeSection P p z x := by
    rw [e]; exact left_mem_Icc.mpr (by linarith)
  have mem (u) (hu : u ∈ P) (ex : p u = x) :
      height (z u) ∈ Icc (height (d x) - h - 2*r x) (height (d x) + h + 2*r x) := by
    rw [← e]
    exact ⟨_,⟨u,⟨hu,ex⟩,rfl⟩,rfl⟩
  obtain ⟨_,⟨u,⟨hu,pu⟩,rfl⟩,hi⟩ := up
  obtain ⟨_,⟨w,⟨hw,pw⟩,rfl⟩,lo⟩ := dn
  refine ⟨⟨⟨u,hu,pu,hi⟩,fun y hy ey => (mem y hy ey).2⟩,⟨w,hw,pw,?_⟩,?_⟩
  · change -height (z w) = _
    linarith
  · intro y hy ey
    change -height (z y) ≤ _
    linarith [(mem y hy ey).1]

/-- Recover both scalar profiles from the two support values of the
section. Compactness gives bounded measurable representatives and
convexity gives continuity at every interior point. -/
theorem Parallel.family {r : Base → ℝ} (H : Parallel P p z r) (k : IsCompact P)
    (v : Convex ℝ P) : ∃ F : Family P p z, ∀ x ∈ F.data.D, F.data.r x = r x := by
  obtain ⟨M,km,vm,n,s,test⟩ := H
  let D := p '' P
  have pos (x) (hx : x ∈ D) := (test x hx).1
  have sec (x) : ∃ d : Base, x ∈ D → planeSection P p z x = {d} + (M + box (r x)) := by
    by_cases h : x ∈ D
    · obtain ⟨d,e⟩ := (test x h).2
      exact ⟨d,fun _ => e⟩
    · exact ⟨0,fun j => (h j).elim⟩
  choose d eq using sec
  obtain ⟨h,peak⟩ := extrema km vm n s pos d eq
  let a (x) := if x ∈ D then height (d x) + h + 2*r x else 0
  let b (x) := if x ∈ D then -height (d x) + h + 2*r x else 0
  let l := height.comp z
  have hi (x) (hx : x ∈ D) : Peak P p l x (a x) := by
    simpa only [a,hx,ite_true] using (peak x hx).1
  have lo (x) (hx : x ∈ D) : Peak P p (-l) x (b x) := by
    simpa only [b,hx,ite_true] using (peak x hx).2
  obtain ⟨ma,ca⟩ := peak_regular (D := D) k v rfl hi (by intro x hx;simp [a,hx])
  obtain ⟨mb,cb⟩ := peak_regular (D := D) k v rfl lo (by intro x hx;simp [b,hx])
  let c (x) := (a x - b x)/2
  let t (x) := (a x + b x - 2*h)/4
  have radius (x) (hx : x ∈ D) : t x = r x := by
    simp only [t,a,b,hx,ite_true]
    ring
  have centre (x) (hx : x ∈ D) : c x = height (d x) := by
    simp only [c,a,b,hx,ite_true]
    ring
  let F (u : E₆ × E₆) := ((l u.1 - (-l) u.2)/2,(l u.1 + (-l) u.2 - 2*h)/4)
  have bounded : ∃ S : Set Base, IsCompact S ∧ ∀ x ∈ D, (c x,t x) ∈ S := by
    have cl := l.continuous_of_finiteDimensional
    have cn := (-l).continuous_of_finiteDimensional
    refine ⟨F '' (P ×ˢ P),(k.prod k).image (by unfold F;fun_prop),?_⟩
    intro x hx
    obtain ⟨u,hu,_,pu⟩ := (hi x hx).1
    obtain ⟨w,hw,_,pw⟩ := (lo x hx).1
    exact ⟨(u,w),⟨hu,hw⟩,by simp only [F,c,t,pu,pw]⟩
  have mc : Measurable (fun x => (c x,t x)) := by
    unfold c t
    fun_prop
  have cont (x) (hx : x ∈ interior D) : ContinuousAt c x ∧ ContinuousAt t x := by
    have u := ca x hx
    have w := cb x hx
    unfold c t
    constructor <;> fun_prop
  let R : Profile := ⟨D,k.image p.continuous_of_finiteDimensional,c,t,
    fun x hx => (radius x hx).symm ▸ pos x hx,mc,bounded,fun x hx => (cont x hx).1,
    fun x hx => (cont x hx).2⟩
  refine ⟨⟨R,rfl,M,km,vm,n,s,?_⟩,radius⟩
  intro x hx
  exact ⟨d x,(centre x hx).symm,(eq x hx).trans (by rw [← radius x hx])⟩

end Matheron.Fibre.Modes
