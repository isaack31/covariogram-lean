import FactorDirect

open Set Module
open scoped Pointwise
noncomputable section
namespace Matheron
open Fibre

/-- A nontrivial product in ambient coordinates, without a prescribed
choice of axes. A centred interval counts as a factor here. -/
def Splits {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E) : Prop :=
  ∃ r : E →ₗ[ℝ] E, (∀ x, r (r x) = r x) ∧ r ≠ 0 ∧ r ≠ LinearMap.id ∧ Mix r K

namespace Factor

variable {E X Y : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {K L : Set E}

private theorem axes (hK : Body K) (f : E →ₗ[ℝ] X) (g : E →ₗ[ℝ] Y)
    (e : E ≃ₗ[ℝ] (X × Y)) (coord : ∀ x, e x = (f x,g x))
    {r : E →ₗ[ℝ] E} (fix : ∀ x, f (r x) = f x) (kill : ∀ x, g (r x) = 0)
    (mix : Mix r K) : e '' K = (f '' K) ×ˢ (g '' K) ∧ Body (f '' K) ∧ Body (g '' K) := by
  have display : e '' K = (f '' K) ×ˢ (g '' K) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [coord]
      exact ⟨⟨x,hx,rfl⟩,⟨x,hx,rfl⟩⟩
    · rintro ⟨⟨x,hx,hf⟩,⟨y,hy,hg⟩⟩
      refine ⟨_,mix _ hx _ hy,?_⟩
      rw [coord,map_add,map_add,fix,kill,map_sub,add_zero,show f y+(f x-f y) = f x by abel,hf,hg]
  have full : (interior (e '' K)).Nonempty := by
    let d := e.toContinuousLinearEquiv.toHomeomorph
    change (interior (d '' K)).Nonempty
    rw [← d.image_interior]
    exact hK.full.image d
  rw [display,interior_prod_eq] at full
  obtain ⟨z,hx,hy⟩ := full
  exact ⟨display,⟨hK.convex.linear_image f,hK.compact.image f.continuous_of_finiteDimensional,_,hx⟩,
    ⟨hK.convex.linear_image g,hK.compact.image g.continuous_of_finiteDimensional,_,hy⟩⟩

private theorem product_step [MeasurableSpace E] [BorelSpace E] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (dim : m+n = 6)
    (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L) (diff : K-K = L-L)
    (f : E →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) (g : E →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (inj : Function.Injective (f.prod g)) (size : finrank ℝ E = 6)
    {r : E →ₗ[ℝ] E} (fix : ∀ x, f (r x) = f x) (kill : ∀ x, g (r x) = 0)
    (p : Mix r K) (q : Mix r L) : Direct K L := by
  let e := LinearEquiv.ofInjectiveOfFinrankEq (f.prod g) inj (by simp [finrank_prod,dim,size])
  obtain ⟨k,a,b⟩ := axes hK f g e (fun _ => rfl) fix kill p
  obtain ⟨l,c,d⟩ := axes hL f g e (fun _ => rfl) fix kill q
  obtain ⟨u,v⟩ := covariograms hK hL eq e k l a b c d
  have one := small hm (by omega) a c u (by rw [← image_sub,← image_sub,diff])
  have two := small hn (by omega) b d v (by rw [← image_sub,← image_sub,diff])
  exact (one.prod two).via e 0 0 (by simpa only [sub_zero] using k)
    (by simpa only [sub_zero] using l)

theorem split_step [MeasurableSpace E] [BorelSpace E]
    (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (diff : K-K = L-L) (size : finrank ℝ E = 6)
    {r : E →ₗ[ℝ] E} (i : ∀ x, r (r x) = r x) (nz : r ≠ 0) (ni : r ≠ LinearMap.id)
    (p : Mix r K) (q : Mix r L) : Direct K L := by
  let X := LinearMap.range r
  let Y := LinearMap.ker r
  let f : E →ₗ[ℝ] X := r.rangeRestrict
  let g : E →ₗ[ℝ] Y := (LinearMap.id-r).codRestrict Y (by
    intro x
    change r (x-r x) = 0
    rw [map_sub,i,sub_self])
  let a : X ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ X)) := LinearEquiv.ofFinrankEq _ _ (by simp)
  let b : Y ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ Y)) := LinearEquiv.ofFinrankEq _ _ (by simp)
  have nx : 0 < finrank ℝ X := by
    by_contra! h
    exact nz (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h)))
  have ny : 0 < finrank ℝ Y := by
    by_contra! h
    have j := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h))
    exact ni (LinearMap.ext fun x => j (i x))
  refine product_step nx ny ((LinearMap.finrank_range_add_finrank_ker r).trans size) hK hL eq diff
    (a.toLinearMap.comp f) (b.toLinearMap.comp g) ?_ size ?_ ?_ p q
  · intro x y he
    have u : f x = f y := a.injective (congrArg Prod.fst he)
    have v : g x = g y := b.injective (congrArg Prod.snd he)
    have j (z) : (f z : E) + (g z : E) = z := by change r z + (z-r z) = z; abel
    exact (j x).symm.trans (by rw [u,v,j])
  · intro x
    exact congrArg a (show f (r x) = f x from Subtype.ext (i x))
  · intro x
    have z : g (r x) = 0 := Subtype.ext (show r x - r (r x) = 0 by rw [i,sub_self])
    rw [LinearMap.comp_apply,z,map_zero]

end Factor

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K L P Q : Set E}

theorem AmbiguousSplit.difference (h : AmbiguousSplit K L P Q) : K-K = L-L := by
  rw [h.sum,h.diff]
  simp only [sub_eq_add_neg,neg_add,neg_neg]
  ac_rfl

theorem Splits.difference (p : Splits K) : Splits (K-K) := by
  obtain ⟨r,i,nz,ni,h⟩ := p
  refine ⟨r,i,nz,ni,?_⟩
  rintro _ ⟨x,hx,y,hy,rfl⟩ _ ⟨u,hu,v,hv,rfl⟩
  refine ⟨_,h x hx u hu,_,h y hy v hv,?_⟩
  simp only [map_sub]
  abel

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Transfer the decomposition of the difference body to both bodies,
as in Bianchi, Theorem 9.1, then classify each lower-dimensional pair. -/
theorem Splits.direct (p : Splits (K-K)) (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (diff : K-K = L-L)
    (size : finrank ℝ E = 6) : Direct K L := by
  obtain ⟨r,i,nz,ni,h⟩ := p
  have g : Mix r (L-L) := diff ▸ h
  rw [sub_eq_add_neg] at h g
  exact Factor.split_step hK hL eq diff size i nz ni
    (h.summand hK.compact hK.convex hK.compact.neg (hK.full.mono interior_subset).neg)
    (g.summand hL.compact hL.convex hL.compact.neg (hL.full.mono interior_subset).neg)

end Matheron
