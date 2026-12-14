import MixedPlane
import HorizontalDensity

open Set Metric MeasureTheory ConvexBody
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.Mean
open Fibre.Modes

/-- A compact graph of nonempty planar sections. Outside the base the
zero body is used only to make the support functions measurable. -/
structure Sheets where
  D : Set Base
  k : IsCompact D
  pos : 0 < volume.real D
  g : Base → Figure
  off : ∀ x ∉ D, g x = 0
  graph : IsCompact {p : Base × Plane | p.1 ∈ D ∧ p.2 ∈ g p.1}

namespace Sheets
variable (A : Sheets)

theorem measurable (u : Plane) : Measurable fun x => (A.g x).innerSupportFun u := by
  apply measurable_of_Ici
  intro b
  let G := {p : Base × Plane | p.1 ∈ A.D ∧ p.2 ∈ A.g p.1}
  have k : IsCompact (G ∩ {p | b ≤ ⟪p.2,u⟫}) :=
    A.graph.inter_right (isClosed_le continuous_const (continuous_snd.inner continuous_const))
  have e : (fun x => (A.g x).innerSupportFun u) ⁻¹' Ici b =
      Prod.fst '' (G ∩ {p | b ≤ ⟪p.2,u⟫}) ∪
        (A.Dᶜ ∩ {x : Base | b ≤ (0 : Figure).innerSupportFun u}) := by
    ext x
    change b ≤ (A.g x).innerSupportFun u ↔ _
    constructor
    · intro h
      by_cases hx : x ∈ A.D
      · obtain ⟨y,hy,eq⟩ := (A.g x).exists_mem_inner_eq_innerSupportFun u
        exact Or.inl ⟨(x,y),⟨⟨hx,hy⟩,h.trans_eq eq.symm⟩,rfl⟩
      · exact Or.inr ⟨hx,by rwa [A.off x hx] at h⟩
    · rintro (⟨⟨x,y⟩,⟨⟨_,hy⟩,hb⟩,rfl⟩ | ⟨hx,h⟩)
      · exact hb.trans (inner_le_innerSupportFun u hy)
      · rw [A.off x hx]
        exact h
  rw [e]
  exact (k.image continuous_fst).measurableSet.union
    (A.k.measurableSet.compl.inter (measurableSet_setOfPred.mpr measurable_const))

theorem bound : ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ A.D, ∀ u : Plane,
    ‖(A.g x).innerSupportFun u‖ ≤ R * ‖u‖ := by
  obtain ⟨C,h⟩ := A.graph.exists_bound_of_continuousOn continuous_snd.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro x hx u
  obtain ⟨y,hy,e⟩ := (A.g x).exists_mem_inner_eq_innerSupportFun u
  rw [← e,Real.norm_eq_abs]
  exact (abs_real_inner_le_norm y u).trans
    (mul_le_mul_of_nonneg_right ((h (x,y) ⟨hx,hy⟩).trans (le_max_left _ _)) (norm_nonneg _))

theorem integrable (u : Plane) :
    IntegrableOn (fun x => (A.g x).innerSupportFun u) A.D := by
  let : IsFiniteMeasure (volume.restrict A.D) := ⟨by simpa using A.k.measure_lt_top⟩
  obtain ⟨R,_,h⟩ := A.bound
  exact Integrable.of_bound (A.measurable u).aestronglyMeasurable (R*‖u‖)
    ((ae_restrict_mem A.k.measurableSet).mono fun x hx => h x hx u)

def meanSupport (u : Plane) := (volume.real A.D)⁻¹ * ∫ x in A.D, (A.g x).innerSupportFun u

theorem realize : ∃ T : Figure, ∀ u, T.innerSupportFun u = A.meanSupport u := by
  have hom (s : ℝ) (hs : 0 < s) (u : Plane) : A.meanSupport (s • u) = s * A.meanSupport u := by
    simp only [meanSupport,innerSupportFun_smul_of_nonneg _ _ hs.le,integral_const_mul]
    ring
  have add (u v : Plane) : A.meanSupport (u+v) ≤ A.meanSupport u + A.meanSupport v := by
    simp only [meanSupport,← mul_add,← integral_add (A.integrable u) (A.integrable v)]
    exact mul_le_mul_of_nonneg_left (integral_mono (A.integrable _)
      ((A.integrable u).add (A.integrable v)) (fun x => support_add_le (A.g x) u v))
      (inv_nonneg.mpr A.pos.le)
  obtain ⟨R,hR,b⟩ := A.bound
  have bd (u : Plane) : A.meanSupport u ≤ R * ‖u‖ := by
    have le : (∫ x in A.D, (A.g x).innerSupportFun u) ≤ ∫ _x in A.D, R*‖u‖ :=
      integral_mono_ae (A.integrable _) (integrableOn_const A.k.measure_lt_top.ne)
        ((ae_restrict_mem A.k.measurableSet).mono fun x hx =>
          (le_abs_self _).trans (by simpa using b x hx u))
    rw [setIntegral_const,smul_eq_mul] at le
    exact (inv_mul_le_iff₀ A.pos).mpr le
  let S := {x : Plane | ∀ v, ⟪x,v⟫ ≤ A.meanSupport v}
  have closed : IsClosed S := by
    rw [show S = ⋂ v, {x : Plane | ⟪x,v⟫ ≤ A.meanSupport v} from
      by ext x; simp [S]]
    exact isClosed_iInter fun _ => isClosed_le (continuous_id.inner continuous_const) continuous_const
  have k : IsCompact S := by
    refine (isCompact_closedBall (0 : Plane) R).of_isClosed_subset closed ?_
    intro x hx
    have j := (hx x).trans (bd x)
    rw [real_inner_self_eq_norm_sq] at j
    rw [Metric.mem_closedBall,dist_zero_right]
    nlinarith [norm_nonneg x]
  have v : Convex ℝ S := by
    intro x hx y hy a b ha hb hab z
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hx z) ha)
      (mul_le_mul_of_nonneg_left (hy z) hb)).trans_eq (by rw [← add_mul,hab,one_mul])
  have attain := Convex.exists_mem_inner_eq_of_sublinear hom add ⟨R,bd⟩
  obtain ⟨x,hx,_⟩ := attain 0
  let T : Figure := ⟨S,v,k,⟨x,hx⟩⟩
  refine ⟨T,fun u => le_antisymm (innerSupportFun_le_iff.mpr fun _ hy => hy u) ?_⟩
  obtain ⟨y,hy,e⟩ := attain u
  exact e.symm.trans_le (inner_le_innerSupportFun u (K := T) hy)

def mean : Figure := A.realize.choose

theorem support (u : Plane) : A.mean.innerSupportFun u = A.meanSupport u :=
  A.realize.choose_spec u

end Sheets
end Matheron.Mean
