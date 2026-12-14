import CapEstimate
import CapPacking
import PhysicalEnergy

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron.Surface
variable {n : ℕ} {K L : Set (EuclideanSpace ℝ (Fin n))}
local notation "V" => EuclideanSpace ℝ (Fin n)

open Caps

/-- Uniform local and global estimates for the field on the original
body. The shell uses the least deficit over all supporting half-spaces. -/
def PhysicalField.LayerControl {p : V → V → ℝ} {D : C(V,V)} (F : PhysicalField K p D)
    (hK : Body K) : Prop :=
  ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
    (∀ u : V, (∫ y in cap hK u t, 1 + ∑ i, F.X i y ^ 2) ≤ B * volume.real (cap hK u t)) ∧
    (∫ y in shell hK t, 1 + ∑ i, F.X i y ^ 2) ≤ C * t

theorem PhysicalField.control {p : V → V → ℝ} {D : C(V,V)} {F : PhysicalField K p D}
    (hK : Body K) (e : F.EnergyBound) : F.LayerControl hK := by
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.compact.measure_lt_top.ne
  obtain ⟨A,ha,a⟩ := e
  let f (y : V) := 1 + ∑ i, F.X i y ^ 2
  have pos (y) : 0 ≤ f y := by unfold f; positivity
  have i (u : V) : IntegrableOn (fun y => Tilt u y * ∑ j, F.X j y ^ 2) K volume := by
    simp_rw [Finset.mul_sum]
    exact integrable_finsetSum _ (fun j _ => Weighted.tilt_sq hK (Lp.memLp _) u)
  have it (u : V) := (tilt_memLp hK u).integrable (by norm_num)
  have hi (u : V) : IntegrableOn (fun y => Tilt u y * f y) K volume := by
    simp only [f,mul_add,mul_one]
    exact (it u).add (i u)
  have b (u : V) : (∫ y in K, Tilt u y * f y) ≤ (1+A) * laplace K u := by
    simp only [f,mul_add,mul_one]
    rw [integral_add (it u) (i u),add_mul,one_mul]
    exact add_le_add (le_refl _) (a u)
  obtain ⟨B,hb,c⟩ := estimate hK pos hi (by positivity) b
  have int : IntegrableOn f K volume := by simpa [Tilt] using hi 0
  obtain ⟨C,hc,d⟩ := layer hK pos int hb c
  exact ⟨B,C,hb,hc,fun t ht => ⟨fun u => c u t ht,d t ht⟩⟩

theorem PhysicalPair.control (F : PhysicalPair K L) (hK : Body K) (hL : Body L) :
    F.left.LayerControl hK ∧ F.right.LayerControl hL := by
  obtain ⟨l,r⟩ := F.energy hK hL
  exact ⟨PhysicalField.control hK l,PhysicalField.control hL r⟩

end Matheron.Surface
