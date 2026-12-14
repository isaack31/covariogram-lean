import MeanSymmetry
import RemainingSix

open Set Metric MeasureTheory Module ConvexBody
open scoped Pointwise
noncomputable section
namespace Matheron.Mean
open Fibre.Modes
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {K L P Q : Set E₆} {p q z : E₆ →ₗ[ℝ] Base} {M N : Set Base} {r s : Base → ℝ}

/-- The residual symmetric figure can vary arbitrarily with the base
point. No measurability of a chosen decomposition is required. -/
theorem Sheets.fixed_part (A : Sheets) (even : ∀ F, defect A.mean F = 0)
    (T : Figure) (h : ∀ x ∈ A.D, ∃ (d : Plane) (Z : Figure), -Z = Z ∧
      A.g x = d +ᵥ (T + Z)) : HasCentre (T : Set Plane) := by
  apply centred
  intro F
  have e := (A.defect_integral F).2
  have j : (∫ x in A.D, defect (A.g x) F) = ∫ _x in A.D, defect T F := by
    refine setIntegral_congr_fun A.k.measurableSet ?_
    intro x hx
    obtain ⟨d,Z,sym,t⟩ := h x hx
    simp only [t,defect_translate,defect_add,defect_symm sym,add_zero]
  rw [j,setIntegral_const,smul_eq_mul,even] at e
  exact mul_left_cancel₀ A.pos.ne' e

/-- Translated sums of an arbitrary fixed compact convex set and
nonnegative multiples of the square in the chosen coordinates. -/
def Thick (P : Set E₆) (p z : E₆ →ₗ[ℝ] Base) (M : Set Base) (r : Base → ℝ) : Prop :=
  IsCompact M ∧ Convex ℝ M ∧ M.Nonempty ∧
    ∀ x ∈ p '' P, 0 ≤ r x ∧ ∃ d : Base, planeSection P p z x = {d} + (M + box (r x))

private theorem to_parallel (t : Thick P p z M r) (cen : HasCentre M) :
    Parallel P p z r := by
  obtain ⟨k,v,n,h⟩ := t
  obtain ⟨a,ha⟩ := cen
  let c := (1/2 : ℝ) • a
  have e : c+c = a := by rw [← add_smul];norm_num
  let T := {-c} + M
  have sym : -T = T := by
    have cl (u : Base) (hu : u ∈ T) : -u ∈ T := by
      obtain ⟨d,hd,w,hw,rfl⟩ := hu
      refine ⟨-c,rfl,a-w,(ha w).mp hw,?_⟩
      rw [mem_singleton_iff.mp hd]
      change -c + (a-w) = -(-c+w)
      calc
        _ = -c + ((c+c)-w) := by rw [e]
        _ = _ := by abel
    exact Set.ext fun x => ⟨fun h => neg_neg x ▸ cl (-x) h,cl x⟩
  refine ⟨T,isCompact_singleton.add k,(convex_singleton _).add v,
    (singleton_nonempty _).add n,sym,?_⟩
  intro x hx
  obtain ⟨nr,d,l⟩ := h x hx
  refine ⟨nr,d+c,?_⟩
  rw [l,show T = {-c}+M from rfl,← add_assoc,← add_assoc,← add_assoc,
    singleton_add_singleton,add_neg_cancel_right]

private def planeEquiv : Base ≃ₗ[ℝ] Plane :=
  LinearEquiv.ofFinrankEq _ _ (by simp [Base,Plane,finrank_prod])

private theorem fixed_centre (t : Thick P p z M r) {A : Sheets}
    (a : A.panel = (p.prod (planeEquiv.toLinearMap.comp z)) '' P)
    (even : ∀ F, defect A.mean F = 0) : HasCentre M := by
  obtain ⟨k,v,n,h⟩ := t
  let e := planeEquiv
  let T : Figure := ⟨e '' M,v.linear_image e.toLinearMap,
    k.image e.toLinearMap.continuous_of_finiteDimensional,n.image _⟩
  have w : HasCentre (T : Set Plane) := by
    apply A.fixed_part even
    have base : A.D = p '' P := by rw [← A.projection,a,image_image];rfl
    intro x hx
    obtain ⟨hr,d,b⟩ := h x (base ▸ hx)
    have kb : IsCompact (box (r x)) := isCompact_Icc.prod isCompact_Icc
    have vb : Convex ℝ (box (r x)) := (convex_Icc _ _).prod (convex_Icc _ _)
    have nb : (box (r x)).Nonempty :=
      ⟨(0,0),⟨neg_nonpos.mpr hr,hr⟩,⟨neg_nonpos.mpr hr,hr⟩⟩
    let Z : Figure := ⟨e '' box (r x),vb.linear_image e.toLinearMap,
      kb.image e.toLinearMap.continuous_of_finiteDimensional,nb.image _⟩
    refine ⟨e d,Z,?_,?_⟩
    · apply SetLike.coe_injective
      rw [coe_neg]
      change -(e '' box (r x)) = e '' box (r x)
      rw [← image_neg,show -box (r x) = box (r x) by ext; simp [box]]
    · have row : (A.g x : Set Plane) = e '' planeSection P p z x := by
        rw [← A.row hx,a]
        ext w
        constructor
        · rintro ⟨u,hu,hu'⟩
          change (p u,e (z u)) = (x,w) at hu'
          exact ⟨z u,⟨u,⟨hu,(Prod.mk.inj hu').1⟩,rfl⟩,(Prod.mk.inj hu').2⟩
        · rintro ⟨_,⟨u,⟨hu,rfl⟩,rfl⟩,rfl⟩
          exact ⟨u,hu,rfl⟩
      apply SetLike.coe_injective
      rw [row,b,image_add,image_singleton,image_add,coe_vadd,coe_add,singleton_add]
      rfl
  have cen := Fibre.centre_of_map (f := e.symm.toLinearMap) w
  change HasCentre (e.symm '' (e '' M)) at cen
  simpa only [image_image,e.symm_apply_apply,image_id'] using cen

/-- No symmetry assumptions on either fixed term. The first-variation
hypotheses hold on the summands selected in balanced_frontier. -/
theorem product_of_thick (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (bad : ¬ Equivalent K L) (a : AmbiguousSplit K L P Q)
    (dp : finrank ℝ (directions P) = 4) (dq : finrank ℝ (directions Q) = 4)
    (ap : ¬ HasCentre ((directions Q).mkQ '' K)) (aq : ¬ HasCentre ((directions P).mkQ '' K))
    (k : Balanced K P Q) (l : Balanced L P Q)
    (kp : LinearMap.ker p = directions Q) (kq : LinearMap.ker q = directions P)
    (iz : Function.Injective (z.comp (directions P ⊓ directions Q : Submodule ℝ E₆).subtype))
    (F : Thick P p z M r) (G : Thick Q q z N s) :
    HasCentre M ∧ HasCentre N ∧
      ((∀ x ∈ p '' P, ∀ y ∈ p '' P, r x = r y) ∨
       (∀ x ∈ q '' Q, ∀ y ∈ q '' Q, s x = s y)) ∧ ProductPair K L := by
  let c := Frame.of_maps p q (planeEquiv.toLinearMap.comp z) kp kq
    (planeEquiv.injective.comp iz)
  obtain ⟨A,u⟩ := c.sheets hK a.sum a.left.1 a.left.2.1
  obtain ⟨B,v⟩ := c.swap.sheets hK (a.sum.trans (add_comm _ _)) a.right.1 a.right.2.1
  have pair := mean_pair hK hL a k l c u v
  have m := fixed_centre F u pair.evenLeft
  have n := fixed_centre G v pair.evenRight
  exact ⟨m,n,productPair_of_parallel_sections hK hL eq bad a dp dq ap aq kp kq iz
    (to_parallel F m) (to_parallel G n)⟩

end Matheron.Mean
