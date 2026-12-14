import TransportDifferential

open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Transport

variable {D : Set V} {r : V → ℝ}
variable {U : Type} [TopologicalSpace U] [PreconnectedSpace U] [Nonempty U]
    [InvolutiveNeg U] [ContinuousNeg U]

variable {C : Cap D r} {p : U → V → Form} {T : U → V → V} (h : Matching C p T)

namespace Matching

include h in
private theorem dmirror {S : V → V} (m : MapsTo S D D) (e : ∀ x ∈ D, C.g (S x) = -C.g x)
    (level : ∀ x ∈ D, r (S x) = r x) {x : V} (hx : x ∈ D) :
    HasFDerivAt (fun z => S z + z) (0 : V →L[ℝ] V) x := by
  let M := (C.H (S x)).symm.toContinuousLinearMap.comp (-(C.H x).toContinuousLinearMap)
  have d : HasFDerivAt S M x :=
    match_deriv C.domain C.inj m e hx (C.dg x hx).hasFDerivAt (C.dg _ (m hx))
  have a : M + ContinuousLinearMap.id ℝ V = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    let w := M v + v
    have t : C.g x w = 0 := by
      have l := level_deriv C m level hx d v
      rw [e x hx, neg_apply] at l
      rw [show w = M v + v from rfl, map_add, neg_eq_iff_eq_neg.mp l, neg_add_cancel]
    have b : C.H (S x) (M v) = -C.H x v := by simp [M]
    have y := m hx
    have zero : C.H (S x) w w = 0 := by
      calc
        _ = C.H (S x) (M v) w + C.H (S x) v w := by simp [w]
        _ = 0 := by
          rw [b, neg_apply, C.symm _ y v w, h.tangent hx y (e x hx) w t,
            C.symm _ hx w v, neg_add_cancel]
    exact show w = 0 from Classical.byContradiction (fun ne => (C.neg _ y w ne).ne zero)
  rw [← a]
  exact d.add (hasFDerivAt_id x)

include h in
/-- The matching identities force central symmetry of the base and of its
height profile. The centre is independent of the chosen directions. -/
theorem symmetry : ∃ c : V, ∀ x ∈ D, c - x ∈ D ∧ r (c - x) = r x := by
  rcases D.eq_empty_or_nonempty with nil|⟨a,ha⟩
  · exact ⟨0, by simp [nil]⟩
  have ex (x : V) (hx : x ∈ D) :
      ∃ y ∈ D, C.g y = -C.g x ∧ r y = r x := by
    obtain ⟨u,_,e⟩ := h.mirror hx
    exact ⟨_,h.move u hx,e,h.level u x hx⟩
  choose! S m pair level using ex
  have d (x : V) (hx : x ∈ D) := h.dmirror (S := S) (fun {z} => m z) pair level hx
  refine ⟨S a + a, fun x hx => ?_⟩
  have eq : S a + a = S x + x := C.domain.is_const_of_fderiv_eq_zero C.convex.isPreconnected
    (fun z hz => (d z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (d z hz).fderiv) ha hx
  rw [eq, add_sub_cancel_right]
  exact ⟨m x hx,level x hx⟩

include h in
theorem centre : HasCentre (closure D) := by
  obtain ⟨c, hc⟩ := h.symmetry
  have m : MapsTo (fun x => c - x) D D := fun {x} hx => (hc x hx).1
  have k := m.closure (continuous_sub_left c)
  exact ⟨c, fun x => ⟨fun hx => k hx, fun hx => by simpa using k hx⟩⟩

end Matching
end Matheron.Transport
