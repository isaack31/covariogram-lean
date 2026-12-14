import TransportJacobian
import TransportLocal

open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Transport

open MeasureTheory

variable {D : Set V} {r : V → ℝ} {U : Type} [TopologicalSpace U]
    {p : U → V → Form} {T : U → V → V}
variable [InvolutiveNeg U]

private theorem patch_image {K : Set V} (kd : K ⊆ D) {F G : V → Form}
    (i : InjOn F (closure D)) (j : InjOn G (closure D)) {S : V → V}
    (m : MapsTo S (closure D) (closure D)) (e : ∀ x ∈ closure D, G (S x) = F x) :
    patch D F (F '' K) = K ∧ patch D G (F '' K) = S '' K := by
  have a : K ⊆ closure D := kd.trans subset_closure
  constructor
  · apply Subset.antisymm
    · rintro x ⟨hx,y,hy,q⟩
      exact i (a hy) hx q ▸ hy
    · exact fun x hx => ⟨a hx,x,hx,rfl⟩
  · apply Subset.antisymm
    · rintro x ⟨hx,y,hy,q⟩
      exact ⟨y,hy,j (m (a hy)) hx ((e _ (a hy)).trans q)⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨m (a hx),x,hx,(e x (a hx)).symm⟩

variable (C : Cap D r) (P : Charts D p) (cr : ContinuousOn r (closure D))
    (tests : ∀ u, TwoTests D r (-(p u)) (p (-u)))

include P cr tests in
private theorem preserve (m : ∀ u, MapsTo (T u) (closure D) (closure D))
    (e : ∀ u x, x ∈ closure D → p (-u) (T u x) = -p u x)
    (u : U) (K : Set V) (kd : K ⊆ D) (k : IsCompact K) :
    volume.real K = volume.real (T u '' K) ∧ (∫ x in K, r x) = ∫ x in T u '' K, r x := by
  have i : InjOn (-(p u)) (closure D) := fun _ hx _ hy q => P.inj u hx hy (neg_injective q)
  have f := (P.continuous u).neg
  have w := k.image_of_continuousOn (f.mono (kd.trans subset_closure))
  have b := (tests u).separate P.compact cr f (P.continuous (-u)) w
  obtain ⟨b₁,b₂⟩ := patch_image kd i (P.inj (-u)) (m u) (e u)
  rwa [b₁,b₂] at b

variable [ContinuousNeg U] [CompactSpace U] [T2Space U]

include C P cr tests in
theorem matching_of_tests
    (split : ∀ u x, x ∈ D → p u x + p (-u) x = C.g x + C.g x) :
    ∃ S, Matching C p S := by
  have ex (u : U) (x : V) (hx : x ∈ closure D) :
      ∃ y ∈ closure D, p (-u) y = -p u x := by
    have a := (P.continuous u).neg
    have b := P.continuous (-u)
    exact match_closed C.domain P.compact a b
      (fun _ hw => ((tests u).separate P.compact cr a b hw).1) hx
  choose! S m e using ex
  have map (u : U) : MapsTo (S u) (closure D) (closure D) := fun {_} => m u _
  have inner := P.matching_on_interior C.domain C.convex map e
  have i (u : U) : InjOn (S u) D := by
    intro x hx y hy a
    apply P.inj u (subset_closure hx) (subset_closure hy)
    apply neg_injective
    rw [← e u x (subset_closure hx), ← e u y (subset_closure hy), a]
  have mov (u : U) : MapsTo (S u) D D := fun {x} hx => (inner u x hx).1
  have localId (u : U) := local_match C.domain (cr.mono subset_closure) (mov u) (i u)
    (fun x hx => (inner u x hx).2) (fun _ hx => P.orientation u hx (mov u hx))
    (P.continuous_jac u (mov u) (fun x hx =>
      (inner u x hx).2.continuousAt.continuousWithinAt)) (preserve P cr tests map e u)
  refine ⟨S,split,fun u x hx => (P.da u x (subset_closure hx)).hasFDerivAt.differentiableAt,
    mov,fun u x hx => e u x (subset_closure hx),fun u x hx => (localId u x hx).2,?_,?_⟩
  · intro x hx
    exact (P.joint_match map e).comp (continuous_id.prodMk
      (continuous_const (y := (⟨x,subset_closure hx⟩ : ↥(closure D)))))
  · exact fun u x hx => ⟨_,(inner u x hx).2,(localId u x hx).1⟩

variable [PreconnectedSpace U] [Nonempty U]

include C P cr tests in
/-- Two compact-window identities in every direction force a centre.
No matching map or preservation law is assumed. -/
theorem centre_of_tests (split : ∀ u x, x ∈ D → p u x + p (-u) x = C.g x + C.g x) :
    HasCentre (closure D) := by
  obtain ⟨_,h⟩ := matching_of_tests C P cr tests split
  exact h.centre

end Matheron.Transport
