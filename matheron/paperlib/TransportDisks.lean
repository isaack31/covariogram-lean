import TransportRigidity

open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Transport

open MeasureTheory

/-- Lateral area after weighting by the length of the vertical part
of the unit normal. For disks the radius of a sum is r(x) + s(y). -/
def diskArea (D E : Set V) (r s : V → ℝ) (F G : V → Form) (W Z : Set Form) : ℝ :=
  ∫ y in patch E G Z, ∫ x in patch D F W, r x + s y

variable {D E : Set V} {r s : V → ℝ} {U : Type} [TopologicalSpace U]
    [InvolutiveNeg U] {p q : U → V → Form}

private theorem continuous_slice (c : ContinuousOn r (closure D)) (k : IsCompact (closure D))
    {F : V → Form} (cf : ContinuousOn F (closure D)) {W : Set Form} (kw : IsCompact W)
    (b : ContinuousOn s E) :
    ContinuousOn (fun y => ∫ x in patch D F W, r x + s y) E := by
  refine (continuousOn_const.add (continuousOn_const.mul b) :
    ContinuousOn (fun y => (∫ x in patch D F W, r x) + volume.real (patch D F W) * s y) E).congr ?_
  exact fun y _ => patch_integral k c cf kw (s y)

theorem tests_of_diskArea (P : Charts D p) (a : ContinuousOn r (closure D))
    (op : IsOpen E) (b : ContinuousOn s E) (varies : ∃ y ∈ E, ∃ z ∈ E, s y ≠ s z)
    (u : U) (cq : ContinuousOn (q u) (closure E)) (iq : InjOn (q u) (closure E))
    (law : ∀ W Z, IsCompact W → IsCompact Z →
      diskArea D E r s (-(p u)) (q u) W Z = diskArea D E r s (p (-u)) (q u) W Z) :
    TwoTests D r (-(p u)) (p (-u)) := by
  obtain ⟨y,hy,z,hz,ne⟩ := varies
  refine ⟨s y,s z,ne,fun W w => ?_⟩
  have eq := local_eq op (continuous_slice a P.compact (P.continuous u).neg w b)
    (continuous_slice a P.compact (P.continuous (-u)) w b) (by
      intro K kd k
      have sub := kd.trans subset_closure
      have h := law W _ w (k.image_of_continuousOn (cq.mono sub))
      have e : patch E (q u) (q u '' K) = K := by
        apply Subset.antisymm
        · rintro x ⟨hx,v,hv,hq⟩
          exact iq (sub hv) hx hq ▸ hv
        · exact fun x hx => ⟨sub hx,x,hx,rfl⟩
      unfold diskArea at h
      rwa [e] at h)
  rintro t ht
  simp only [mem_insert_iff, mem_singleton_iff] at ht
  rcases ht with rfl|rfl
  · exact eq hy
  · exact eq hz

variable [ContinuousNeg U] [CompactSpace U] [T2Space U] [PreconnectedSpace U] [Nonempty U]

/-- At fixed vertical direction, equality on all compact pairs of
horizontal windows suffices. The direction parameter can be any compact
connected space with a continuous involution. -/
theorem centre_of_diskArea (C : Cap D r) (P : Charts D p) (a : ContinuousOn r (closure D))
    (split : ∀ u x, x ∈ D → p u x + p (-u) x = C.g x + C.g x)
    (op : IsOpen E) (b : ContinuousOn s E) (varies : ∃ y ∈ E, ∃ z ∈ E, s y ≠ s z)
    (cq : ∀ u, ContinuousOn (q u) (closure E)) (iq : ∀ u, InjOn (q u) (closure E))
    (law : ∀ u W Z, IsCompact W → IsCompact Z →
      diskArea D E r s (-(p u)) (q u) W Z = diskArea D E r s (p (-u)) (q u) W Z) :
    HasCentre (closure D) :=
  centre_of_tests C P a
    (fun u => tests_of_diskArea P a op b varies u (cq u) (iq u) (law u)) split

end Matheron.Transport
