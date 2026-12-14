import BoundaryVariation
import PaperLib.Geometry.Convex.LpMinkowski.Basic
import Mathlib.Analysis.Convex.Continuous

open MeasureTheory Set ConvexBody Metric
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.Mean

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Figure := ConvexBody Plane

theorem support_add_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : ConvexBody E) (x y : E) :
    A.innerSupportFun (x+y) ≤ A.innerSupportFun x + A.innerSupportFun y := by
  apply innerSupportFun_le_iff.mpr
  intro u hu
  rw [inner_add_right]
  exact add_le_add (inner_le_innerSupportFun _ hu) (inner_le_innerSupportFun _ hu)

theorem support_continuous {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : ConvexBody E) : Continuous A.innerSupportFun := by
  have v : ConvexOn ℝ univ A.innerSupportFun := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ s t hs ht _
    apply (support_add_le _ _ _).trans
    rw [innerSupportFun_smul_of_nonneg A x hs,innerSupportFun_smul_of_nonneg A y ht]
    exact le_rfl
  simpa using v.continuousOn_interior

/-- Symmetric bilinear mixed area, normalized by V(A,A) = area(A). -/
def mixed (A B : Figure) : ℝ := mixedQuermassintegral 0 A B

def area (A : Figure) := volume.real (A : Set Plane)

theorem swap (A B : Figure) : mixed A B = mixed B A := by
  rw [mixed,mixed,mixedQuermassintegral_def,mixedQuermassintegral_def,
    ← mixedVolume_comp_perm _ (Equiv.swap (0 : Fin 2) 1)]
  congr 1
  funext r
  fin_cases r <;> rfl

theorem diag (A : Figure) : mixed A A = area A := by
  rw [mixed,mixedQuermassintegral_self,quermassintegralMixed_zero (by decide)]
  rfl

theorem add_right (A B C : Figure) : mixed A (B+C) = mixed A B + mixed A C :=
  mixedQuermassintegral_add_right (by decide) _ _ _

theorem add_left (A B C : Figure) : mixed (A+B) C = mixed A C + mixed B C := by
  rw [swap,add_right,swap C A,swap C B]

theorem scale_right (A B : Figure) {s : ℝ} (hs : 0 ≤ s) : mixed A (s • B) = s * mixed A B :=
  mixedQuermassintegral_smul_right (by decide) hs _ _

theorem area_sum (A B : Figure) : area (A+B) = area A + 2*mixed A B + area B := by
  rw [← diag,add_left,add_right,add_right,diag,diag,swap B A]
  ring

theorem area_flip (A : Figure) : area (-A) = area A := by
  rw [area,area,coe_neg,measureReal_def,Measure.measure_neg]
  rfl

theorem mixed_flip (A B : Figure) : mixed (-A) (-B) = mixed A B := by
  have e := area_sum (-A) (-B)
  have f : (-A)+(-B) = -(A+B) := by
    apply SetLike.coe_injective
    rw [coe_add,coe_neg,coe_neg,coe_neg,coe_add,neg_add]
  rw [f,area_flip,area_flip,area_flip,area_sum] at e
  linarith

def defect (A F : Figure) := mixed A F - mixed A (-F)

theorem defect_add (A B F : Figure) : defect (A+B) F = defect A F + defect B F := by
  simp only [defect,add_left]
  ring

theorem defect_neg (A F : Figure) : defect (-A) F = -defect A F := by
  have h := mixed_flip A (-F)
  rw [neg_neg] at h
  rw [defect,defect,h,mixed_flip,neg_sub]

theorem defect_symm {A : Figure} (h : -A = A) (F : Figure) : defect A F = 0 := by
  have j := defect_neg A F
  rw [h] at j
  linarith

theorem defect_translate (A F : Figure) (x : Plane) : defect (x +ᵥ A) F = defect A F := by
  have t (B : Figure) : mixed (x +ᵥ A) B = mixed A B := by
    simpa only [zero_vadd,mixed] using mixedQuermassintegral_vadd 0 x 0 A B
  rw [defect,defect,t,t]

theorem area_delta (A F : Figure) {s : ℝ} (hs : 0 ≤ s) :
    area (A + s • F) - area (A + s • (-F)) = 2*s*defect A F := by
  have n : s • (-F) = -(s • F) := by
    apply SetLike.coe_injective
    rw [coe_smul,coe_neg,coe_neg,coe_smul,smul_set_neg]
  rw [area_sum,area_sum,scale_right _ _ hs,scale_right _ _ hs,n,area_flip,defect]
  ring

/-- Zero odd mixed area with all tests forces symmetry, even for
segments and points. The unit disk ensures positive area. -/
theorem centred (A : Figure) (h : ∀ F, defect A F = 0) : HasCentre (A : Set Plane) := by
  let U : Figure := ⟨Metric.closedBall 0 1,convex_closedBall _ _,isCompact_closedBall _ _,
    ⟨0,mem_closedBall_self zero_le_one⟩⟩
  have sym : -U = U := by
    apply SetLike.coe_injective
    ext x
    change -x ∈ Metric.closedBall (0 : Plane) 1 ↔ x ∈ Metric.closedBall (0 : Plane) 1
    simp [Metric.mem_closedBall]
  let B := A + U
  have pos : (interior (B : Set Plane)).Nonempty := by
    obtain ⟨a,ha⟩ := A.nonempty
    refine ⟨a,mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨1,zero_lt_one,?_⟩)⟩
    intro x hx
    refine ⟨a,ha,x-a,?_,add_sub_cancel _ _⟩
    change x-a ∈ Metric.closedBall (0 : Plane) 1
    simpa [Metric.mem_closedBall,← dist_eq_norm] using (show dist x a ≤ 1 from (mem_ball.mp hx).le)
  have e : mixed B (-B) = area B := by
    have d : defect B B = 0 := by
      rw [show B = A+U from rfl,defect_add,h,defect_symm sym,add_zero]
    rw [defect,diag,sub_eq_zero] at d
    exact d.symm
  have m : volume.real (Boundary.mid (B : Set Plane)) = area B := by
    let r : ℝ := 1/2
    have hr : 0 ≤ r := by norm_num [r]
    have eq : Boundary.mid (B : Set Plane) = ((r • B + r • (-B) : Figure) : Set Plane) := by
      rw [Boundary.mid,show (1:ℝ)-1/2=r by norm_num [r]]
      simp only [coe_add,coe_smul,coe_neg]
      rfl
    rw [eq]
    change area (r • B + r • (-B)) = area B
    rw [← diag,add_left,add_right,add_right]
    have sc (C D : Figure) : mixed (r • C) (r • D) = r*(r*mixed C D) := by
      rw [scale_right _ _ hr,swap,scale_right _ _ hr,swap D C]
    rw [sc,sc,sc,sc,diag,diag,area_flip,swap (-B) B,e]
    unfold r
    ring
  have cen : HasCentre (B : Set Plane) := by
    by_contra n
    have lt := Boundary.mid_strict (D := (B : Set Plane)) ⟨B.convex,B.isCompact,pos⟩ n
    have f : volume (Boundary.mid (B : Set Plane)) ≠ ⊤ :=
      ((B.isCompact.smul _).add (B.isCompact.neg.smul _)).measure_lt_top.ne
    exact (ENNReal.toReal_strict_mono f lt).ne m.symm
  obtain ⟨c,hc⟩ := cen
  apply Fibre.centre_of_closed c
  intro x hx
  apply Fibre.cancel_subset A.isCompact A.convex U.isCompact U.nonempty
    (C := {c-x}) _ (mem_singleton _)
  rintro _ ⟨y,hy,u,hu,rfl⟩
  change y+u ∈ (A : Set Plane) + ↑U
  rw [mem_singleton_iff.mp hy,show c-x+u=c-(x+ -u) by abel]
  have neg : -u ∈ U := by rw [← sym];exact neg_mem_neg.mpr hu
  exact (hc _).mp ⟨x,hx,-u,neg,rfl⟩

end Matheron.Mean
