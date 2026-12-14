import TransportLevel

open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Transport

variable {D : Set V} {r : V → ℝ}

/-- Differentiate a matching map without choosing a differentiable family
of directions. Injectivity is only required on the open base. -/
theorem match_deriv {F G : V → Form} {S : V → V} (op : IsOpen D) (inj : InjOn G D)
    (m : MapsTo S D D) (eq : ∀ x ∈ D, G (S x) = -F x) {x : V} (hx : x ∈ D)
    {A : V →L[ℝ] Form} {B : V ≃L[ℝ] Form}
    (a : HasFDerivAt F A x) (b : HasStrictFDerivAt G (B : V →L[ℝ] Form) (S x)) :
    HasFDerivAt S (B.symm.toContinuousLinearMap.comp (-A)) x := by
  have rel : G ∘ S =ᶠ[𝓝 x] -F := (op.eventually_mem hx).mono eq
  have lim : Tendsto (G ∘ S) (𝓝 x) (𝓝 (G (S x))) := by
    rw [eq x hx]
    exact (a.neg.continuousAt.tendsto.congr' rel.symm)
  have c : ContinuousAt S x := by
    intro W hW
    have hn : G '' (W ∩ D) ∈ 𝓝 (G (S x)) := by
      rw [← b.map_nhds_eq_of_equiv]
      exact image_mem_map (inter_mem hW (op.mem_nhds (m hx)))
    change S ⁻¹' W ∈ 𝓝 x
    have hg : (G ∘ S) ⁻¹' (G '' (W ∩ D)) ∈ 𝓝 x := lim hn
    filter_upwards [hg, op.mem_nhds hx] with y hy h
    obtain ⟨z,⟨hz,zd⟩,e⟩ := hy
    have ez : z = S y := inj zd (m h) e
    exact show S y ∈ W from ez ▸ hz
  exact HasFDerivAt.of_comp_of_leftInverse c b.hasFDerivAt a.neg rel B.symm_apply_apply

/-- Two gradient charts indexed by opposite normals, matched on the base.
The signed Jacobian condition is essential for the tangent argument. -/
structure Matching {U : Type} [TopologicalSpace U] [Neg U] (C : Cap D r)
    (p : U → V → Form) (T : U → V → V) : Prop where
  split : ∀ u x, x ∈ D → p u x + p (-u) x = C.g x + C.g x
  diff : ∀ u x, x ∈ D → DifferentiableAt ℝ (p u) x
  move : ∀ u, MapsTo (T u) D D
  pair : ∀ u x, x ∈ D → p (-u) (T u x) = -p u x
  level : ∀ u x, x ∈ D → r (T u x) = r x
  cont : ∀ x ∈ D, Continuous fun u => T u x
  jac : ∀ u x, x ∈ D → ∃ M : V →L[ℝ] V, HasFDerivAt (T u) M x ∧ M.det = 1

variable {U : Type} [TopologicalSpace U] [PreconnectedSpace U] [Nonempty U]
    [InvolutiveNeg U] [ContinuousNeg U]

variable {C : Cap D r} {p : U → V → Form} {T : U → V → V} (h : Matching C p T)

theorem double_zero {f : Form} (h : f + f = 0) : f = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  exact add_self_eq_zero.mp (show f v + f v = 0 from congrArg (fun g : Form => g v) h)

namespace Matching

include h in
theorem mirror {x : V} (hx : x ∈ D) :
    ∃ u, T u x = T (-u) x ∧ C.g (T u x) = -C.g x := by
  have fixed (u : U) (e : T u x = x) : C.g x = 0 := by
    have a := h.split u x hx
    have b := h.pair u x hx
    rw [e] at b
    rw [b,add_neg_cancel] at a
    exact double_zero a.symm
  obtain ⟨u,e⟩ := C.coincidence hx (fun u => T u x) (h.cont x hx)
    (fun u => h.move u hx) (fun u => h.level u x hx) fixed
  refine ⟨u,e,?_⟩
  have a := h.pair (-u) x hx
  rw [neg_neg, ← e] at a
  have b := h.split u _ (h.move u hx)
  rw [a, h.pair u x hx, ← neg_add, add_comm (p (-u) x), h.split u x hx] at b
  apply eq_neg_of_add_eq_zero_left
  apply double_zero
  rw [add_add_add_comm, ← b, neg_add_cancel]

end Matching
end Matheron.Transport
