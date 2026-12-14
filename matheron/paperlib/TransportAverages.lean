import TransportDisks

open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Transport

open MeasureTheory

variable {D E : Set V} {r s : V → ℝ} {U : Type} [TopologicalSpace U]
    [InvolutiveNeg U] {p q : U → V → Form}
/-- A second family may have noninjective gradients. Only two
windows with distinct conditional means are needed per direction. -/
def DistinctMeans (E : Set V) (s : V → ℝ) (G : V → Form) : Prop :=
  ∃ a b : ℝ, a ≠ b ∧ ∀ t ∈ ({a,b} : Set ℝ), ∃ Z : Set Form,
    IsCompact Z ∧ volume.real (patch E G Z) ≠ 0 ∧
    (∫ y in patch E G Z, s y) = volume.real (patch E G Z) * t

private theorem factor_area {F G : V → Form} {W Z : Set Form} {t : ℝ}
    (d : IsCompact (closure D)) (e : IsCompact (closure E))
    (cr : ContinuousOn r (closure D)) (cs : ContinuousOn s (closure E))
    (cf : ContinuousOn F (closure D)) (cg : ContinuousOn G (closure E))
    (w : IsCompact W) (z : IsCompact Z)
    (avg : (∫ y in patch E G Z, s y) = volume.real (patch E G Z) * t) :
    diskArea D E r s F G W Z = volume.real (patch E G Z) * ∫ x in patch D F W, r x + t := by
  have k := compact_patch e cg z
  have i := (cs.mono inter_subset_left).integrableOn_compact (μ := volume) k
  unfold diskArea
  simp_rw [patch_integral d cr cf w]
  rw [integral_add (continuousOn_const.integrableOn_compact k)
    (i.const_mul _), integral_const_mul, setIntegral_const, smul_eq_mul, avg]
  ring

variable [ContinuousNeg U] [CompactSpace U] [T2Space U] [PreconnectedSpace U] [Nonempty U]

theorem centre_of_means (C : Cap D r) (P : Charts D p) (a : ContinuousOn r (closure D))
    (split : ∀ u x, x ∈ D → p u x + p (-u) x = C.g x + C.g x)
    (e : IsCompact (closure E)) (b : ContinuousOn s (closure E))
    (cq : ∀ u, ContinuousOn (q u) (closure E)) (diff : ∀ u, DistinctMeans E s (q u))
    (law : ∀ u W Z, IsCompact W → IsCompact Z →
      diskArea D E r s (-(p u)) (q u) W Z = diskArea D E r s (p (-u)) (q u) W Z) :
    HasCentre (closure D) := by
  refine centre_of_tests C P a (fun u => ?_) split
  obtain ⟨l,h,ne,test⟩ := diff u
  refine ⟨l,h,ne,fun W w t ht => ?_⟩
  obtain ⟨Z,z,m,avg⟩ := test t ht
  have eq := law u W Z w z
  rw [factor_area P.compact e a b (P.continuous u).neg (cq u) w z avg,
    factor_area P.compact e a b (P.continuous (-u)) (cq u) w z avg] at eq
  exact mul_left_cancel₀ m eq

end Matheron.Transport
