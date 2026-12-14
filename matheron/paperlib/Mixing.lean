import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Group.Pointwise

open Set
open scoped Pointwise
noncomputable section
namespace Matheron.Fibre

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {A B C : Set V}

/-- One-sided cancellation of a compact, nonempty Minkowski summand. -/
theorem cancel_subset (ha : IsCompact A) (va : Convex ℝ A)
    (hb : IsCompact B) (nb : B.Nonempty) (h : C + B ⊆ A + B) : C ⊆ A := by
  intro x hx
  by_contra hn
  obtain ⟨f,t,lt,gt⟩ := geometric_hahn_banach_closed_point va ha.isClosed hn
  obtain ⟨y,hy,hy'⟩ := hb.exists_isMaxOn nb f.continuous.continuousOn
  obtain ⟨u,hu,v,hv,e⟩ := h (show x+y ∈ C+B from ⟨_,hx,_,hy,rfl⟩)
  change u+v = x+y at e
  have he : f u + f v = f x + f y := by rw [← map_add,← map_add,e]
  exact (add_lt_add_of_lt_of_le ((lt u hu).trans gt) (hy' hv)).ne he

/-- A set is closed under mixing one factor with the complementary factor. -/
def Mix (r : V →ₗ[ℝ] V) (A : Set V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, y + r (x-y) ∈ A

theorem Mix.complement {r : V →ₗ[ℝ] V} (h : Mix r A) : Mix (LinearMap.id-r) A := by
  intro x hx y hy
  convert h y hy x hx using 1
  simp only [LinearMap.sub_apply,LinearMap.id_apply,map_sub]
  abel

/-- Each compact convex summand inherits the product structure. -/
theorem Mix.summand {r : V →ₗ[ℝ] V} (h : Mix r (A+B))
    (ha : IsCompact A) (va : Convex ℝ A) (hb : IsCompact B) (nb : B.Nonempty) : Mix r A := by
  intro x hx y hy
  refine cancel_subset (C := {y+r (x-y)}) ha va hb nb ?_ (mem_singleton _)
  rintro _ ⟨u,hu,z,hz,rfl⟩
  rw [mem_singleton_iff.mp hu]
  have H := h (x+z) ⟨_,hx,_,hz,rfl⟩ (y+z) ⟨_,hy,_,hz,rfl⟩
  rwa [add_sub_add_right_eq_sub,add_right_comm] at H

end Matheron.Fibre
