import LineCharts
import TransferDirect

open Set Module
open scoped Pointwise
noncomputable section
namespace Matheron
open Fibre

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K L P Q : Set E}

private theorem horizontal (P : Set E) :
    ∃ f : E →ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ (E ⧸ directions P))),
      (∀ x, f x = 0 ↔ x ∈ directions P) ∧ (∀ x ∈ P, ∀ y ∈ P, f x = f y) := by
  let e : (E ⧸ directions P) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ (E ⧸ directions P))) :=
    LinearEquiv.ofFinrankEq _ _ (by simp)
  let f := e.toLinearMap.comp (directions P).mkQ
  have vanish (x) : f x = 0 ↔ x ∈ directions P :=
    e.map_eq_zero_iff.trans (Submodule.Quotient.mk_eq_zero _)
  refine ⟨f,vanish,?_⟩
  intro x hx y hy
  rw [← sub_eq_zero,← map_sub,vanish]
  exact Submodule.subset_span ⟨x,hx,y,hy,rfl⟩

private theorem height (S : Submodule ℝ E) (dim : finrank ℝ S = 1) :
    ∃ z : E →ₗ[ℝ] ℝ, ∀ x ∈ S, z x = 0 → x = 0 := by
  obtain ⟨T,h⟩ := S.exists_isCompl
  let w : S ≃ₗ[ℝ] ℝ := LinearEquiv.ofFinrankEq _ _ (by simpa using dim)
  refine ⟨w.toLinearMap.comp (S.projectionOnto T h),?_⟩
  intro x hx eq
  let v : S := ⟨x,hx⟩
  change w (S.projectionOnto T h (v : E)) = 0 at eq
  rw [Submodule.projectionOnto_apply_left,w.map_eq_zero_iff] at eq
  exact congrArg Subtype.val eq

/-- If the summands meet along a line, it suffices to classify pairs
in the dimension of each summand plus one. Both dimensions are strictly
smaller than the ambient dimension by the two codimension bounds. -/
theorem AmbiguousSplit.shared_line [MeasurableSpace E] [BorelSpace E]
    (h : AmbiguousSplit K L P Q) (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L)
    (line : finrank ℝ (directions P ⊓ directions Q : Submodule ℝ E) = 1)
    (ihP : AllDirect (finrank ℝ (directions P) + 1))
    (ihQ : AllDirect (finrank ℝ (directions Q) + 1)) : Direct K L := by
  have p := (directions P).finrank_quotient_add_finrank
  have q := (directions Q).finrank_quotient_add_finrank
  have rank := h.rank
  obtain ⟨f,hf,cf⟩ := horizontal Q
  obtain ⟨g,hg,cg⟩ := horizontal P
  obtain ⟨z,hz⟩ := height _ line
  have inj : Function.Injective ((f.prod g).prod z) := by
    intro x y he
    rw [← sub_eq_zero,← map_sub] at he
    change ((f (x-y),g (x-y)),z (x-y)) = ((0,0),0) at he
    simp only [Prod.mk.injEq] at he
    exact sub_eq_zero.mp (hz _ ⟨(hg _).mp he.1.2,(hf _).mp he.1.1⟩ he.2)
  obtain ⟨e,A,B,s,t,a,b,k,l⟩ := line_charts hK h.sum h.diff h.left h.right f g z inj
    (by simp only [finrank_prod,finrank_euclideanSpace_fin,finrank_self]; omega) cf cg
  have m := (match_iff hK hL k l).mpr eq
  refine (direct_of_match a b m ?_ ?_).via e s t k l
  · rw [finrank_euclideanSpace_fin,show finrank ℝ (E ⧸ directions Q) + 2 =
        finrank ℝ (directions P) + 1 by omega]
    exact ihP
  · rw [finrank_euclideanSpace_fin,show finrank ℝ (E ⧸ directions P) + 2 =
        finrank ℝ (directions Q) + 1 by omega]
    exact ihQ

end Matheron
