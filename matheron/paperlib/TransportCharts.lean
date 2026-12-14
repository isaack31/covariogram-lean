import TransportTests

open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Transport

open MeasureTheory

/-- Nonsingular gradient charts, including the boundary of the base.
Continuity in the direction is required only for the gradients. -/
structure Charts (D : Set V) {U : Type} [TopologicalSpace U] (p : U → V → Form) where
  compact : IsCompact (closure D)
  joint : Continuous (fun z : U × ↥(closure D) => p z.1 z.2)
  inj : ∀ u, InjOn (p u) (closure D)
  A : U → V → V ≃L[ℝ] Form
  da : ∀ u x, x ∈ closure D → HasStrictFDerivAt (p u) (A u x : V →L[ℝ] Form) x
  cont : ∀ u, ContinuousOn (fun x => (A u x : V →L[ℝ] Form)) D
  neg : ∀ u x, x ∈ D → ∀ v, v ≠ 0 → A u x v v < 0

variable {D : Set V} {r : V → ℝ} {U : Type} [TopologicalSpace U]
    {p : U → V → Form} {T : U → V → V}
namespace Charts
variable (P : Charts D p)

include P in
theorem continuous (u : U) : ContinuousOn (p u) (closure D) :=
  fun x hx => (P.da u x hx).continuousAt.continuousWithinAt

variable [InvolutiveNeg U]
/-- The derivative prescribed by the two charts, before using any
area or level information. -/
def linear (u : U) (x y : V) : V ≃L[ℝ] V :=
  ((P.A u x).trans (ContinuousLinearEquiv.neg ℝ)).trans (P.A (-u) y).symm

variable [ContinuousNeg U] [CompactSpace U] [T2Space U]

include P in
theorem joint_match (m : ∀ u, MapsTo (T u) (closure D) (closure D))
    (e : ∀ u x, x ∈ closure D → p (-u) (T u x) = -p u x) :
    Continuous (fun z : U × ↥(closure D) => T z.1 z.2) := by
  let : CompactSpace ↥(closure D) := isCompact_iff_compactSpace.mp P.compact
  let F (z : U × ↥(closure D)) := (z.1, p z.1 z.2)
  have f : Continuous F := continuous_fst.prodMk P.joint
  have i : Function.Injective F := by
    rintro ⟨u,x⟩ ⟨v,y⟩ h
    obtain ⟨rfl,a⟩ := Prod.mk.inj h
    exact Prod.ext rfl (Subtype.ext (P.inj u x.2 y.2 a))
  let J (z : U × ↥(closure D)) : U × ↥(closure D) := (-z.1, ⟨T z.1 z.2, m z.1 z.2.2⟩)
  have c : Continuous J := by
    rw [(f.isClosedEmbedding i).isEmbedding.continuous_iff]
    have a : F ∘ J = fun z : U × ↥(closure D) => (-z.1, -p z.1 z.2) :=
      funext fun z => Prod.ext rfl (e z.1 z.2 z.2.2)
    rw [a]
    exact continuous_fst.neg.prodMk P.joint.neg
  exact continuous_subtype_val.comp c.snd

include P in
theorem matching_on_interior (op : IsOpen D) (v : Convex ℝ D)
    (m : ∀ u, MapsTo (T u) (closure D) (closure D))
    (e : ∀ u x, x ∈ closure D → p (-u) (T u x) = -p u x)
    (u : U) (x : V) (hx : x ∈ D) :
    T u x ∈ D ∧ HasFDerivAt (T u) (P.linear u x (T u x) : V →L[ℝ] V) x := by
  have h : closure D ∈ 𝓝 x := mem_of_superset (op.mem_nhds hx) subset_closure
  have c : ContinuousOn (T u) (closure D) := continuousOn_iff_continuous_domRestrict.mpr
    ((P.joint_match m e).comp (continuous_const.prodMk continuous_id))
  have a : p (-u) ∘ T u =ᶠ[𝓝 x] -(p u) := (eventually_mem_set.mpr h).mono (e u)
  have b := P.da (-u) _ (m u (subset_closure hx))
  have d : HasStrictFDerivAt (T u) (P.linear u x (T u x) : V →L[ℝ] V) x :=
    HasStrictFDerivAt.of_comp_of_leftInverse
      (f'symm := (P.A (-u) (T u x)).symm.toContinuousLinearMap) (c.continuousAt h) b
      (P.da u x (subset_closure hx)).neg a (P.A (-u) (T u x)).symm_apply_apply
  refine ⟨?_,d.hasFDerivAt⟩
  have n : closure D ∈ 𝓝 (T u x) := by
    rw [← d.map_nhds_eq_of_equiv]
    change (T u) ⁻¹' closure D ∈ 𝓝 x
    exact mem_of_superset h (m u)
  have b' := v.interior_closure_eq_interior_of_nonempty_interior
    (by rw [op.interior_eq]; exact ⟨x,hx⟩)
  have i := mem_interior_iff_mem_nhds.mpr n
  rwa [b', op.interior_eq] at i

end Charts
end Matheron.Transport
