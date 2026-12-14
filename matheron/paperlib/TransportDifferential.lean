import TransportMirror

open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Transport

theorem level_deriv {D : Set V} {r : V → ℝ} (C : Cap D r) {F : V → V}
    (m : MapsTo F D D) (e : ∀ x ∈ D, r (F x) = r x) {x : V} (hx : x ∈ D)
    {M : V →L[ℝ] V} (d : HasFDerivAt F M x) (v : V) :
    C.g (F x) (M v) = C.g x v := by
  have a := (C.dr _ (m hx)).comp x d
  have rel : r ∘ F =ᶠ[𝓝 x] r := (C.domain.eventually_mem hx).mono e
  exact congrArg (fun l : Form => l v) (a.unique ((C.dr _ hx).congr_of_eventuallyEq rel))

variable {D : Set V} {r : V → ℝ}
variable {U : Type} [TopologicalSpace U] [InvolutiveNeg U]

variable {C : Cap D r} {p : U → V → Form} {T : U → V → V} (h : Matching C p T)

namespace Matching

include h in
private theorem dsplit (u : U) {x : V} (hx : x ∈ D) (v : V) :
    fderiv ℝ (p u) x v + fderiv ℝ (p (-u)) x v = C.H x v + C.H x v := by
  have a := (h.diff u x hx).hasFDerivAt.add (h.diff (-u) x hx).hasFDerivAt
  have b := (C.dg x hx).hasFDerivAt
  have rel : p u + p (-u) =ᶠ[𝓝 x] C.g + C.g :=
    (C.domain.eventually_mem hx).mono (h.split u)
  exact congrArg (fun l : V →L[ℝ] Form => l v) (a.unique ((b.add b).congr_of_eventuallyEq rel))

include h in
private theorem dpair (u : U) {x : V} (hx : x ∈ D) (reg : C.g x ≠ 0)
    (rev : C.g (T u x) = -C.g x) (v : V) (hv : C.g x v = 0) :
    fderiv ℝ (p (-u)) (T u x) v = fderiv ℝ (p u) x v := by
  obtain ⟨M, d, jac⟩ := h.jac u x hx
  have t := reverse_tangent reg jac (fun w => by
    have r := level_deriv C (h.move u) (h.level u) hx d w
    rw [rev, neg_apply] at r
    exact neg_eq_iff_eq_neg.mp r) v hv
  have a := (h.diff (-u) _ (h.move u hx)).hasFDerivAt.comp x d
  have b := (h.diff u x hx).hasFDerivAt.neg
  have e : p (-u) ∘ T u =ᶠ[𝓝 x] -(p u) := (C.domain.eventually_mem hx).mono (h.pair u)
  have f := congrArg (fun l : V →L[ℝ] Form => l v) (a.unique (b.congr_of_eventuallyEq e))
  simpa only [ContinuousLinearMap.comp_apply, neg_apply, t, map_neg,
    neg_inj] using f

variable [PreconnectedSpace U] [Nonempty U] [ContinuousNeg U]

include h in
/-- Differentiate the two matching maps separately at fixed opposite
directions. The direction of coincidence need not depend smoothly on x. -/
theorem tangent {x y : V} (hx : x ∈ D) (hy : y ∈ D) (eq : C.g y = -C.g x)
    (v : V) (hv : C.g x v = 0) : C.H y v = C.H x v := by
  by_cases reg : C.g x = 0
  · have e := C.inj hy hx (by simp [eq,reg])
    rw [e]
  obtain ⟨u,e,g⟩ := h.mirror hx
  have a := h.dpair u hx reg g v hv
  have b := h.dpair (-u) hx reg (e ▸ g) v hv
  have yi := C.inj (h.move u hx) hy (g.trans eq.symm)
  rw [yi] at a
  rw [neg_neg, ← e, yi] at b
  have c := h.dsplit u hy v
  rw [a,b,add_comm, h.dsplit u hx v] at c
  apply sub_eq_zero.mp
  apply double_zero
  rw [sub_add_sub_comm, c, sub_self]

end Matching
end Matheron.Transport
