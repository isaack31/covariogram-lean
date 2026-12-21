import SliceWidths
import ConcaveChord
import Mathlib.Analysis.Convex.Hull

/-! A constant or triangular profile is possible only for the convex
hull of two antipodal pairs. No continuity at the endpoints is assumed. -/
open Set MeasureTheory Matheron.Corner Matheron.Fibre
open scoped Pointwise
noncomputable section
namespace Matheron.FourRays

def FourHull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : Set E) : Prop :=
  ∃ p q : E, T = convexHull ℝ {p,q,-p,-q}

namespace Panel
variable {D : Set (ℝ × ℝ)} (h : Panel D)

include h

private theorem endpoint {A B : ℝ} (aff : ∀ s ∈ Ico (0:ℝ) 1, width D s = A+B*s) :
    width D 1 = A+B := by
  apply le_antisymm
  · have m := h.concave.2 (show (0:ℝ) ∈ Icc (-1:ℝ) 1 by norm_num)
      (show (1:ℝ) ∈ Icc (-1:ℝ) 1 by norm_num) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simp only [smul_eq_mul,mul_zero,mul_one,zero_add,aff 0 (by norm_num),
      aff (1/2) (by norm_num)] at m
    linarith only [m]
  · let F (z : (ℝ × ℝ) × (ℝ × ℝ)) := (z.1.1,z.2.1,z.1.2-z.2.2)
    let g (s : ℝ) := (s,s,A+B*s)
    have sub : Ico (0:ℝ) 1 ⊆ g ⁻¹' (F '' (D ×ˢ D)) := by
      intro s hs
      obtain ⟨u,v,hu,hv,e⟩ := h.ends (show s ∈ Icc (-1:ℝ) 1 from ⟨by linarith [hs.1],hs.2.le⟩)
      exact ⟨((s,u),(s,v)),⟨hu,hv⟩,by simp [F,g,e,aff s hs]⟩
    have cf : Continuous F := by unfold F; fun_prop
    have cg : Continuous g := by unfold g; fun_prop
    have cl := closure_minimal sub (((h.compact.prod h.compact).image cf).isClosed.preimage cg)
    rw [closure_Ico zero_ne_one] at cl
    obtain ⟨⟨⟨s,u⟩,⟨t,v⟩⟩,⟨hu,hv⟩,e⟩ := cl (right_mem_Icc.mpr zero_le_one)
    change (s,t,u-v) = (1,1,A+B*1) at e
    simp only [Prod.mk.injEq,mul_one] at e
    rcases e with ⟨rfl,rfl,ew⟩
    exact ew.ge.trans (h.bound hu hv)

private theorem cover {p q : ℝ × ℝ} (hp : p ∈ D) (hq : q ∈ D)
    {a b u v : ℝ} (ha : (0,a) ∈ convexHull ℝ {p,q,-p,-q})
    (hb : (0,b) ∈ convexHull ℝ {p,q,-p,-q})
    (hu : (1,u) ∈ convexHull ℝ {p,q,-p,-q}) (hv : (1,v) ∈ convexHull ℝ {p,q,-p,-q})
    (aff : ∀ s ∈ Icc (0:ℝ) 1, width D s = (1-s)*(a-b)+s*(u-v)) : FourHull D := by
  let V : Set (ℝ × ℝ) := {p,q,-p,-q}
  let Q := convexHull ℝ V
  have cq : Convex ℝ Q := convex_convexHull ℝ V
  have sub : Q ⊆ D := convexHull_min (by
    rintro w hw
    simp only [V,mem_insert_iff,mem_singleton_iff] at hw
    rcases hw with rfl|rfl|rfl|rfl
    · exact hp
    · exact hq
    · exact h.sym _ hp
    · exact h.sym _ hq) h.convex
  have opp : Q ⊆ -Q := by
    refine convexHull_min ?_ cq.neg
    intro w hw
    change -w ∈ Q
    apply subset_convexHull ℝ V
    simp only [V,mem_insert_iff,mem_singleton_iff] at hw
    rcases hw with h'|h'|h'|h' <;> simp [V,h']
  have right {s z : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (hz : (s,z) ∈ D) : (s,z) ∈ Q := by
    have mix {x y : ℝ} (hx : (0,x) ∈ Q) (hy : (1,y) ∈ Q) :
        (s,(1-s)*x+s*y) ∈ Q := by
      simpa only [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul,mul_zero,mul_one,zero_add] using
        cq hx hy (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
    have high := mix ha hu
    have low := mix hb hv
    have fibre := slice_convex cq s
    exact fibre.ordConnected.out (x := (1-s)*b+s*v) (y := (1-s)*a+s*u) low high
      (show z ∈ Icc _ _ from ⟨by linarith only [aff s hs,h.bound (sub high) hz],
        by linarith only [aff s hs,h.bound hz (sub low)]⟩)
  refine ⟨p,q,Subset.antisymm ?_ sub⟩
  rintro ⟨s,z⟩ hz
  have hs : s ∈ Icc (-1:ℝ) 1 := h.proj ▸ (show s ∈ Prod.fst '' D from ⟨(s,z),hz,rfl⟩)
  rcases le_total 0 s with pos|neg
  · exact right ⟨pos,hs.2⟩ hz
  · have m : (-s,-z) ∈ Q := right ⟨neg_nonneg.mpr neg,by linarith [hs.1]⟩ (h.sym _ hz)
    exact neg_mem_neg.mp (show -(s,z) ∈ -Q from opp m)

private theorem flat {k : ℝ} (f : ∀ s ∈ Ico (0:ℝ) 1, width D s = k) : FourHull D := by
  have one : width D 1 = k := by
    simpa using h.endpoint (A := k) (B := 0) (by intro s hs; simp [f s hs])
  obtain ⟨u,v,hu,hv,eq⟩ := h.ends (show (1:ℝ) ∈ Icc (-1:ℝ) 1 by norm_num)
  let V : Set (ℝ × ℝ) := {(1,u),(1,v),-(1,u),-(1,v)}
  have sub : V ⊆ convexHull ℝ V := subset_convexHull ℝ V
  have U : ((1:ℝ),u) ∈ convexHull ℝ V := sub (by simp [V])
  have W : ((1:ℝ),v) ∈ convexHull ℝ V := sub (by simp [V])
  have mid {x y : ℝ} (hx : (1,x) ∈ convexHull ℝ V) (hy : -(1,y) ∈ convexHull ℝ V) :
      (0,(x-y)/2) ∈ convexHull ℝ V := by
    have m := convex_convexHull ℝ V hx hy (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    convert m using 1
    ext <;> simp
    ring
  refine h.cover hu hv (mid U (y := v) (sub (by simp [V]))) (mid W (y := u) (sub (by simp [V]))) U W ?_
  intro s hs
  have e : width D s = k := hs.2.eq_or_lt.elim (fun l => l.symm ▸ one) (fun l => f s ⟨hs.1,l⟩)
  rw [e,← one,← eq]
  ring

private theorem tent {k : ℝ} (f : ∀ s ∈ Ico (0:ℝ) 1, width D s = k*(1-s)) : FourHull D := by
  obtain ⟨u,_,hu,_,_⟩ := h.ends (show (1:ℝ) ∈ Icc (-1:ℝ) 1 by norm_num)
  obtain ⟨a,b,ha,hb,ab⟩ := h.ends (show (0:ℝ) ∈ Icc (-1:ℝ) 1 by norm_num)
  have na : ((0:ℝ),-a) ∈ D := by simpa using h.sym _ ha
  have nb : ((0:ℝ),-b) ∈ D := by simpa using h.sym _ hb
  have center : b = -a := by linarith only [ab,h.bound ha na,h.bound nb hb]
  have zero := f 0 ⟨le_rfl,zero_lt_one⟩
  have one : width D 1 = 0 := by
    simpa using h.endpoint (A := k) (B := -k) (by intro s hs; rw [f s hs]; ring)
  let V : Set (ℝ × ℝ) := {(1,u),(0,a),-(1,u),-(0,a)}
  have sub : V ⊆ convexHull ℝ V := subset_convexHull ℝ V
  have U : ((1:ℝ),u) ∈ convexHull ℝ V := sub (by simp [V])
  refine h.cover hu ha (a := a) (b := b) (sub (by simp [V])) (sub (by simp [V,center])) U U ?_
  intro s hs
  rw [ab,zero]
  rcases hs.2.eq_or_lt with rfl|lt
  · rw [one]; ring
  · rw [f s ⟨hs.1,lt⟩]; ring

theorem regular (bad : ¬ FourHull D) : RegularChord (width D) := by
  refine ⟨h.concave.subset (Icc_subset_Icc (by norm_num) le_rfl) (convex_Icc _ _),h.decreasing,
    fun _ _ => measureReal_nonneg,?_,?_⟩
  · rintro ⟨_,f⟩
    exact bad (h.flat f)
  · rintro ⟨_,f⟩
    exact bad (h.tent f)

end Panel

end Matheron.FourRays
