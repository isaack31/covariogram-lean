import TransportAverages
import SquareFamilies
import SixFrontier

open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Transport

open MeasureTheory

local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {K L A B : Set E₆} {l : E₆ →ₗ[ℝ] V} {D E : Set V} {r s : V → ℝ}
    {U : Type} [TopologicalSpace U] [InvolutiveNeg U] [ContinuousNeg U] [CompactSpace U]
    [T2Space U] [PreconnectedSpace U] [Nonempty U] {p q : U → V → Form}

private theorem asymmetric_base (hK : Body K) (plane : PlaneOverlap K L A B)
    (ker : LinearMap.ker l = directions B) (sur : Function.Surjective l)
    (base : closure D = l '' A) : ¬ HasCentre (closure D) := by
  obtain ⟨a,_,_,_,ap,_⟩ := plane
  have t := projected_source hK a.sum a.left.1 a.left.2.1 ker sur ap 0
  rw [base]
  intro c
  apply t.asymmetric
  have h := Fibre.centre_of_map (f := LinearMap.inl ℝ V ℝ) c
  rw [image_image] at h
  exact h

/-- On a six-dimensional exceptional split the disk area identity
must fail on a pair of compact sets of horizontal normals. -/
theorem disk_obstruction (hK : Body K) (plane : PlaneOverlap K L A B)
    (ker : LinearMap.ker l = directions B) (sur : Function.Surjective l)
    (base : closure D = l '' A)
    (C : Cap D r) (P : Charts D p) (a : ContinuousOn r (closure D))
    (split : ∀ u x, x ∈ D → p u x + p (-u) x = C.g x + C.g x)
    (op : IsOpen E) (b : ContinuousOn s E) (varies : ∃ y ∈ E, ∃ z ∈ E, s y ≠ s z)
    (cq : ∀ u, ContinuousOn (q u) (closure E)) (iq : ∀ u, InjOn (q u) (closure E)) :
    ∃ u W Z, IsCompact W ∧ IsCompact Z ∧
      diskArea D E r s (-(p u)) (q u) W Z ≠ diskArea D E r s (p (-u)) (q u) W Z := by
  by_contra! law
  exact asymmetric_base hK plane ker sur base
    (centre_of_diskArea C P a split op b varies cq iq law)

/-- If the second chart is not injective, an exceptional split satisfying the
area identity requires collapse of the conditional means in some direction. -/
theorem collapsed_means (hK : Body K) (plane : PlaneOverlap K L A B)
    (ker : LinearMap.ker l = directions B) (sur : Function.Surjective l)
    (base : closure D = l '' A)
    (C : Cap D r) (P : Charts D p) (a : ContinuousOn r (closure D))
    (split : ∀ u x, x ∈ D → p u x + p (-u) x = C.g x + C.g x)
    (e : IsCompact (closure E)) (b : ContinuousOn s (closure E))
    (cq : ∀ u, ContinuousOn (q u) (closure E))
    (law : ∀ u W Z, IsCompact W → IsCompact Z →
      diskArea D E r s (-(p u)) (q u) W Z = diskArea D E r s (p (-u)) (q u) W Z) :
    ∃ u, ¬ DistinctMeans E s (q u) := by
  by_contra! diff
  exact asymmetric_base hK plane ker sur base (centre_of_means C P a split e b cq diff law)

end Matheron.Transport
