import FactorVolume

open Set Module
open scoped Pointwise
noncomputable section
namespace Matheron

namespace Direct

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A C : Set X} {B D : Set Y}

theorem translate (a : X) (h : ∀ x, x ∈ A ↔ x+a ∈ C) : Direct A C := by
  refine ⟨LinearMap.id,fun _ => rfl,?_,a,?_⟩
  · intro x hx y _
    change y+(x-y) ∈ A
    rwa [show y+(x-y) = x by abel]
  · rw [add_singleton,image_image]
    simp only [mirror_apply,LinearMap.id_apply,sub_self,sub_zero]
    ext x
    constructor
    · intro hx
      exact ⟨x-a,(h _).mpr (by simpa using hx),sub_add_cancel _ _⟩
    · rintro ⟨y,hy,rfl⟩
      exact (h _).mp hy

theorem of_equivalent (h : Equivalent A C) : Direct A C := by
  rcases h with ⟨a,u⟩|⟨a,u⟩
  · exact translate a u
  · apply flip
    apply translate (-a)
    intro x
    rw [mem_neg,neg_add,neg_neg,add_comm,← sub_eq_add_neg]
    exact u x

/-- Reflections in different factors can be combined into one
reflection in a complementary subspace. -/
theorem prod (x : Direct A C) (y : Direct B D) : Direct (A ×ˢ B) (C ×ˢ D) := by
  obtain ⟨p,hp,mp,c,rfl⟩ := x
  obtain ⟨q,hq,mq,d,rfl⟩ := y
  refine ⟨p.prodMap q,fun u => Prod.ext (hp u.1) (hq u.2),?_,(c,d),?_⟩
  · intro u hu v hv
    exact ⟨mp _ hu.1 _ hv.1,mq _ hu.2 _ hv.2⟩
  · rw [add_singleton,add_singleton,add_singleton,image_image,image_image,image_image]
    ext z
    constructor
    · rintro ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩
      exact ⟨(a,b),⟨ha,hb⟩,Prod.ext ea eb⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨⟨u.1,hu.1,rfl⟩,⟨u.2,hu.2,rfl⟩⟩

end Direct
namespace Factor

private theorem segment {A : Set ℝ} (a : IsCompact A) (v : Convex ℝ A) (n : A.Nonempty) :
    ∃ x y, x ≤ y ∧ A = Icc x y := by
  have h := eq_Icc_csInf_csSup_of_connected_bdd_closed
    (show IsConnected A from ⟨n,v.isPreconnected⟩) a.bddBelow a.bddAbove a.isClosed
  exact ⟨_,_,csInf_le_csSup n a.bddBelow a.bddAbove,h⟩

private theorem line {A B : Set ℝ} (a : Body A) (b : Body B)
    (diff : A-A = B-B) : Direct A B := by
  obtain ⟨p,q,pq,rfl⟩ := segment a.compact a.convex (a.full.mono interior_subset)
  obtain ⟨u,v,uv,rfl⟩ := segment b.compact b.convex (b.full.mono interior_subset)
  have length (a b c d : ℝ) (ab : a ≤ b) (h : Icc a b - Icc a b = Icc c d - Icc c d) :
      b-a ≤ d-c := by
    have m : b-a ∈ Icc c d - Icc c d := by
      rw [← h]
      exact ⟨b,⟨ab,le_rfl⟩,a,⟨le_rfl,ab⟩,rfl⟩
    obtain ⟨x,hx,y,hy,e⟩ := m
    change x-y = b-a at e
    rw [← e]
    exact sub_le_sub hx.2 hy.1
  have l := le_antisymm (length _ _ _ _ pq diff) (length _ _ _ _ uv diff.symm)
  apply Direct.translate (u-p)
  intro x
  simp only [mem_Icc]
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ X]
    {K L : Set E}

omit [FiniteDimensional ℝ X] in
theorem image_body (hK : Body K) (e : E ≃ₗ[ℝ] X) : Body (e '' K) := by
  let f := e.toContinuousLinearEquiv.toHomeomorph
  refine ⟨hK.convex.linear_image e.toLinearMap,hK.compact.image f.continuous,?_⟩
  change (interior (f '' K)).Nonempty
  rw [← f.image_interior]
  exact hK.full.image f

theorem small {n : ℕ} (pos : 0 < n) (lt : n < 6)
    {A B : Set (EuclideanSpace ℝ (Fin n))} (a : Body A) (b : Body B)
    (eq : covariogram A = covariogram B) (diff : A-A = B-B) : Direct A B := by
  by_cases same : Equivalent A B
  · exact Direct.of_equivalent same
  by_cases one : n = 1
  · let e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] ℝ := LinearEquiv.ofFinrankEq _ _ (by simp [one])
    have d := line (image_body a e) (image_body b e) (by rw [← image_sub,← image_sub,diff])
    exact d.via e 0 0 (by simp) (by simp)
  have low := Ambiguous.four_le (K := A) (by omega) ⟨a,B,b,eq,same⟩
  interval_cases n
  · exact allDirect_four a b eq same
  · exact allDirect_five a b eq same

end Factor
end Matheron
