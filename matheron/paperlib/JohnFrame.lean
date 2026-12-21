import JohnContacts
import SupportChart

/-! A planar symmetric body has linear coordinates in which the unit disk
is inscribed and three ordered contact strips contain the entire body. -/
open Set Real Module Metric
open scoped Pointwise
noncomputable section
namespace Matheron.FourRays

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : Set E} {μ : E ≃L[ℝ] (ℝ × ℝ)} {β γ : ℝ}

structure JohnFrame (T : Set E) (μ : E ≃L[ℝ] (ℝ × ℝ)) (β γ : ℝ) : Prop where
  ordered : Ordered β γ
  disk : ∀ p, (μ p).1^2 + (μ p).2^2 ≤ 1 → p ∈ T
  strips : ∀ p ∈ T, |(μ p).1| ≤ 1 ∧ |cos β*(μ p).1 + sin β*(μ p).2| ≤ 1 ∧
    |sin γ*(μ p).2 - cos γ*(μ p).1| ≤ 1

theorem JohnFrame.boundary (f : JohnFrame T μ β γ) (body : Body T) (p : E)
    (hp : p ∈ frontier T) : Strips β γ (μ p).1 (μ p).2 := by
  obtain ⟨x,b,g⟩ := f.strips p (body.compact.isClosed.frontier_subset hp)
  refine ⟨x,?_,b,g⟩
  have op : IsOpen {q | (μ q).1^2 + (μ q).2^2 < 1} := isOpen_lt (by fun_prop) continuous_const
  exact le_of_not_gt fun h => hp.2 (interior_maximal (fun q hq => f.disk q
    (le_of_lt hq)) op h)

private theorem orient (ν : E ≃L[ℝ] (ℝ × ℝ)) (norm : ∀ p, (ν p).1^2+(ν p).2^2 = ‖p‖^2)
    (aligned : Aligned (ContactAngles T ν)) :
    ∃ (e : E ≃L[ℝ] (ℝ × ℝ)) (x β γ : ℝ), (∀ p, (e p).1^2+(e p).2^2 = ‖p‖^2) ∧
      Ordered β γ ∧ x ∈ ContactAngles T e ∧ x+β ∈ ContactAngles T e ∧ x-γ ∈ ContactAngles T e := by
  obtain ⟨x,b,g,hx,ord,h|h⟩ := aligned
  · exact ⟨ν,x,b,g,norm,ord,hx,h⟩
  let e := ν.trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ))
  have rev {a : ℝ} (ha : a ∈ ContactAngles T ν) : -a ∈ ContactAngles T e := by
    intro p hp
    change |cos (-a)*(ν p).1 + sin (-a)*(-(ν p).2)| ≤ 1
    rw [cos_neg,sin_neg,neg_mul_neg]; exact ha p hp
  refine ⟨e,-x,b,g,fun p => ?_,ord,rev hx,?_,?_⟩
  · change (ν p).1^2+(-(ν p).2)^2 = ‖p‖^2
    rw [neg_sq,norm]
  · rw [show -x+b = -(x-b) by ring]
    exact rev h.1
  · rw [show -x-g = -(x+g) by ring]
    exact rev h.2

theorem john_frame [FiniteDimensional ℝ E] (body : Body T) (sym : -T = T)
    (dim : finrank ℝ E = 2) : ∃ μ β γ, JohnFrame T μ β γ := by
  have neg (p) (hp : p ∈ T) : -p ∈ T := by rw [← sym]; exact neg_mem_neg.mpr hp
  obtain ⟨A,j⟩ := Convex.exists_linearEquiv_isAffineJohnPosition_of_symm
    body.convex body.compact body.full neg
  have s (p) (hp : p ∈ A '' T) : -p ∈ A '' T := by
    obtain ⟨x,hx,rfl⟩ := hp
    exact ⟨-x,neg x hx,map_neg A x⟩
  obtain ⟨ν,norm,aligned⟩ := ordered_chart dim (body.convex.linear_image A.toLinearMap)
    (body.compact.image A.toContinuousLinearEquiv.continuous) s j
  obtain ⟨e,t,b,g,iso,ord,ht,hb,hg⟩ := orient ν norm aligned
  let μ := (A.toContinuousLinearEquiv.trans e).trans (projectionChart t 1 one_ne_zero)
  have x (p) : (μ p).1 = cos t*(e (A p)).1 + sin t*(e (A p)).2 := div_one _
  have y (p) : (μ p).2 = cos t*(e (A p)).2 - sin t*(e (A p)).1 := rfl
  refine ⟨μ,b,g,ord,?_,?_⟩
  · intro p hp
    have unit : (μ p).1^2+(μ p).2^2 = ‖A p‖^2 := by
      rw [x,y,← iso]
      linear_combination ((e (A p)).1^2+(e (A p)).2^2) * (cos_sq_add_sin_sq t)
    have mem : A p ∈ closedBall (0:E) 1 :=
      mem_closedBall_zero_iff.mpr (by nlinarith only [unit,hp])
    obtain ⟨q,hq,eq⟩ := j.closedBall_subset mem
    rwa [← A.injective eq]
  · intro p hp
    have h : A p ∈ A '' T := ⟨p,hp,rfl⟩
    rw [x,y]
    refine ⟨ht _ h,?_,?_⟩
    · have h' := hb _ h
      rw [cos_add,sin_add] at h'
      ring_nf at h' ⊢
      exact h'
    · have h' := hg _ h
      rw [cos_sub,sin_sub] at h'
      rw [← abs_neg]
      ring_nf at h' ⊢
      exact h'

end Matheron.FourRays
