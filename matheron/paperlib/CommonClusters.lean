import UniformMoments
import GenericFamily

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate BigOperators
noncomputable section
namespace Matheron.Liu

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}
local notation "V" => E →L[ℝ] ℂ

/-- Local geometric input, prior to power sums. On bounded discs the chosen
subfamily gives the full common zeros off local analytic exceptional sets.
No generic set of lines, global factors or analytic moments are supplied. -/
def CommonClusters (K L : Set E) : Prop :=
  ∃ m : V → ℂ → ℕ, Dominated K m ∧ LocalClusters m ∧
    ∀ n : ℕ, OffZeros {v : V | ∀ a : ℂ, ‖a‖ ≤ (n:ℝ)+1 →
      m v a = common (ray K v) (ray L v) a}

theorem CommonClusters.regular (hK : Body K) (hL : Body L)
    (h : CommonClusters K L) : RegularMoments K L := by
  obtain ⟨m,dom,loc,off⟩ := h
  let s := fun n : ℕ => {v : V | ∀ a : ℂ, ‖a‖ ≤ (n:ℝ)+1 →
    m v a = common (ray K v) (ray L v) a}
  have o : ∀ n, OffZeros (s n) := off
  obtain ⟨S,gen,sub⟩ := generic_of_offZeros o
  have eq (v : V) (hv : v ∈ ⋂ n, s n) : m v = common (ray K v) (ray L v) := by
    funext a
    obtain ⟨n,hn⟩ := exists_nat_gt ‖a‖
    exact (mem_iInter.mp hv n) a (by linarith)
  refine ⟨S,gen,fun k hk => ?_⟩
  let P := fun v => powerMoment (m v) k
  have c : Continuous P := loc.continuous_moment dom hK hk
  have e (v : V) (hv : v ∈ ⋂ n, s n) : P v = commonSum K L k v := by
    unfold P commonSum
    rw [eq v hv]
  have hom' (t : ℂ) (ht : t ≠ 0) : (fun w : V => P (t • w)) = fun w => t^k * P w := by
    refine Continuous.ext_on (dense_smul_of_offZeros o ht) (by fun_prop) (by fun_prop) ?_
    intro w hw
    exact (e _ hw.2).trans ((commonSum_smul hK hL w k (by omega) t).trans
      (congrArg (fun z => t^k * z) (e _ hw.1).symm))
  have hom (t : ℂ) (v : V) : P (t • v) = t^k * P v := by
    have same : (fun z : ℂ => P (z • v)) = fun z => z^k * P v :=
      Continuous.ext_on (dense_compl_singleton (0:ℂ)) (by fun_prop) (by fun_prop)
        (fun z hz => congrFun (hom' z hz) v)
    exact congrFun same t
  let : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  refine ⟨P, analytic_of_homogeneous_harmonic (by omega : 0 < k) c hom
    (fun _ hg => loc.harmonic_moment dom hK hk hg) 0, fun v hv =>
      Eventually.of_forall fun t => ?_⟩
  rw [hom, e v (sub hv), commonSum_smul hK hL v k (by omega) t]

theorem CommonClusters.factorization (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (h : CommonClusters K L) :
    ∃ A B, Factorization K L A B :=
  (h.regular hK hL).factorization hK hL eq

end Matheron.Liu
