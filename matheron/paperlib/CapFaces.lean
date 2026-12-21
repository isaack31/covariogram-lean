import CapSupport
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! In dimension two, finitely many oriented tangent directions give only
finitely many forward endpoints, even if the body is not polygonal. -/

open MeasureTheory Set Filter Metric FormalMultilinearSeries
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Matheron.SignedCaps
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {A B C D F : Set E} {u v w x : E} {h : ℝ}

open Submodule Module

theorem collinear (dim : finrank ℝ E = 2) {f y : E} (nw : w ≠ 0) (nf : f ≠ 0)
    (wf : ⟪w,f⟫ = 0) (wy : ⟪w,y⟫ = 0) : ∃ t : ℝ, t • f = y := by
  have sub : (ℝ ∙ f) ≤ (ℝ ∙ w)ᗮ :=
    span_le.mpr (singleton_subset_iff.mpr (mem_orthogonal_singleton_iff_inner_right.mpr wf))
  have e : (ℝ ∙ f) = (ℝ ∙ w)ᗮ := by
    refine Submodule.eq_of_le_of_finrank_eq sub ?_
    have h := (ℝ ∙ w).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton nw,dim] at h
    rw [finrank_span_singleton nf]
    omega
  apply mem_span_singleton.mp
  rw [e]
  exact mem_orthogonal_singleton_iff_inner_right.mpr wy

/-- Last point in direction f on a supporting line normal to w. -/
def Tip (A : Set E) (f w p : E) :=
  p ∈ A ∧ (∀ x ∈ A, ⟪w,x⟫ ≤ ⟪w,p⟫) ∧ ∀ t : ℝ, 0 < t → p + t • f ∉ A

private theorem unique_tip (dim : finrank ℝ E = 2) {f : E} (nw : w ≠ 0) (nf : f ≠ 0)
    (wf : ⟪w,f⟫ = 0) : {p | Tip A f w p}.Subsingleton := by
  rintro p ⟨hp,mp,ep⟩ q ⟨hq,mq,eq⟩
  have same := le_antisymm (mq p hp) (mp q hq)
  obtain ⟨t,ht⟩ := collinear dim nw nf wf (y := p-q) (by rw [inner_sub_right,same,sub_self])
  rcases lt_trichotomy t 0 with lt|zt|gt
  · have e : p + (-t) • f = q := by rw [neg_smul,ht]; abel
    exact (ep _ (neg_pos.mpr lt) (e.symm ▸ hq)).elim
  · exact sub_eq_zero.mp (by simpa only [zt,zero_smul] using ht.symm)
  · have e : q + t • f = p := by rw [ht]; abel
    exact (eq t gt (e.symm ▸ hp)).elim

omit [FiniteDimensional ℝ E] in
private theorem Tip.rescale {p f : E} {s : ℝ} (t : Tip A f (s • w) p) (ps : 0 < s) :
    Tip A f w p := by
  refine ⟨t.1,fun x hx => ?_,t.2.2⟩
  have b := t.2.1 x hx
  rw [real_inner_smul_left,real_inner_smul_left] at b
  exact le_of_mul_le_mul_left b ps

def endpoints (A : Set E) (f : E) :=
  {p | f ≠ 0 ∧ ∃ w : E, w ≠ 0 ∧ ⟪w,f⟫ = 0 ∧ Tip A f w p}

theorem finite_endpoints (dim : finrank ℝ E = 2) (A : Set E) (f : E) :
    (endpoints A f).Finite := by
  rcases (endpoints A f).eq_empty_or_nonempty with h|⟨p,nf,w,nw,wf,_⟩
  · rw [h]; exact finite_empty
  refine ((unique_tip (A := A) dim nw nf wf).finite.union
    (unique_tip (A := A) dim (neg_ne_zero.mpr nw) nf (by rw [inner_neg_left,wf,neg_zero])).finite).subset ?_
  rintro q ⟨_,u,nu,uf,tu⟩
  obtain ⟨s,hs⟩ := collinear dim nf nw (by rw [real_inner_comm,wf])
    (y := u) (by rw [real_inner_comm,uf])
  rcases lt_trichotomy s 0 with lt|zt|gt
  · right
    have e : (-s) • (-w) = u := by rw [neg_smul,smul_neg,neg_neg,hs]
    exact Tip.rescale (e.symm ▸ tu : Tip A f ((-s) • (-w)) q) (neg_pos.mpr lt)
  · exact (nu (by simpa [zt] using hs.symm)).elim
  · left
    exact Tip.rescale (hs.symm ▸ tu : Tip A f (s • w) q) gt

theorem separating_direction (dim : finrank ℝ E = 2) (a : Body A) (out : x ∉ A)
    (nu : u ≠ 0) : ∃ v, H A v < ⟪v,x⟫ ∧ ∀ t : ℝ, u + t • v ≠ 0 := by
  let O := {v | H A v < ⟪v,x⟫}
  have op : IsOpen O := isOpen_lt (a.continuous_support 0) (continuous_id.inner continuous_const)
  have notsub : ¬ O ⊆ (↑(ℝ ∙ u) : Set E) := by
    intro sub
    have e := (ℝ ∙ u).eq_top_of_nonempty_interior'
      ((show O.Nonempty from separate a out).mono (interior_maximal sub op))
    have r := finrank_span_singleton (K := ℝ) nu
    rw [e,finrank_top,dim] at r
    contradiction
  obtain ⟨v,hv,nv⟩ := not_subset.mp notsub
  refine ⟨v,hv,fun t ht => nv (mem_span_singleton.mpr ⟨-t⁻¹,?_⟩)⟩
  have nt : t ≠ 0 := by intro z; exact nu (by simpa [z] using ht)
  have e : u = -(t • v) := eq_neg_of_add_eq_zero_left ht
  rw [e,neg_smul,smul_neg,neg_neg,inv_smul_smul₀ nt]

end Matheron.SignedCaps
