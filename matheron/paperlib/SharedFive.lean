import Mathlib.Analysis.InnerProductSpace.Dual
import LineCharts

open Set Module
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.Fibre

local notation "E₅" => EuclideanSpace ℝ (Fin 5)
local notation "Plane" => ℝ × ℝ
local notation "Space" => (Plane × Plane) × ℝ

private def coord (u v : E₅) : E₅ →ₗ[ℝ] Plane :=
  (innerSL ℝ u).toLinearMap.prod (innerSL ℝ v).toLinearMap

private theorem extend {a b c d : E₅} (h : LinearIndependent ℝ ![d,c,a,b]) :
    ∃ z : E₅ →ₗ[ℝ] ℝ, Function.Injective (((coord a d).prod (coord b c)).prod z) := by
  let S := Submodule.span ℝ (range ![d,c,a,b])
  obtain ⟨w,hw⟩ := S.exists_of_finrank_lt (by
    unfold S
    rw [finrank_span_eq_card h]
    simp)
  have i : LinearIndependent ℝ ![w,d,c,a,b] := h.finCons (by simpa only [one_smul] using hw 1 one_ne_zero)
  refine ⟨(innerSL ℝ w).toLinearMap,?_⟩
  intro x y he
  change (((⟪a,x⟫,⟪d,x⟫),(⟪b,x⟫,⟪c,x⟫)),⟪w,x⟫) =
    (((⟪a,y⟫,⟪d,y⟫),(⟪b,y⟫,⟪c,y⟫)),⟪w,y⟫) at he
  simp only [Prod.mk.injEq] at he
  apply InnerProductSpace.ext_inner_left_basis
    (Module.Basis.mk i (i.span_eq_top_of_card_eq_finrank (by simp)).ge)
  intro j
  simp only [Module.Basis.mk_apply]
  fin_cases j
  · exact he.2
  · exact he.1.1.2
  · exact he.1.2.2
  · exact he.1.1.1
  · exact he.1.2.1

variable {K L : Set E₅}

/-- Four independent normals leave one unrestricted coordinate. This
also accommodates direct sums, where one source may be a graph. -/
theorem shared_five (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L) :
    ∃ (e : E₅ ≃ₗ[ℝ] Space) (A B : Set (Plane × ℝ)) (s t : Space), Source A ∧ Source B ∧
      (fun x => e x - s) '' K = fuse A B ∧ (fun x => e x - t) '' L = fuse A (-B) := by
  obtain ⟨_,_,_,_,_,_,cross,sum,diff,l,r⟩ := covariogram_split (by decide) hK hL eq bad
  obtain ⟨pa,pb⟩ := summand_data hK bad sum diff
  obtain ⟨a,ha,d,hd,b,hb,c,hc,i⟩ := (cross.mixed hK).independent
  obtain ⟨z,iz⟩ := extend i
  apply line_charts hK sum diff pa pb (coord a d) (coord b c) z iz (by simp [finrank_prod])
  · exact fun x hx y hy => Prod.ext (l a ha x hx y hy) (l d hd x hx y hy)
  · exact fun x hx y hy => Prod.ext (r b hb x hx y hy) (r c hc x hx y hy)

end Matheron.Fibre
