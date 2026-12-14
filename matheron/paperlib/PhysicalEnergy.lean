import WeightBound
import PhysicalPair

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron.Surface
variable {n : ℕ} {K L : Set (EuclideanSpace ℝ (Fin n))}
local notation "V" => EuclideanSpace ℝ (Fin n)

open Weighted

/-- A bound on the whole vector field with a single constant, independent
of both the frequency magnitude and its direction. -/
def PhysicalField.EnergyBound {p : V → V → ℝ} {D : C(V,V)} (F : PhysicalField K p D) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ u : V,
    (∫ y in K, Tilt u y * ∑ i, F.X i y ^ 2) ≤ C * laplace K u

theorem field_energy {A B : C(V,ℝ)} {p q : V → V → ℝ} {D : C(V,V)}
    (hK : Body K) (hL : Body L) (F : PhysicalField K p D)
    (h : ShiftFamily K A B p) (g : ShiftFamily L A (reflect B) q)
    (wgt : WeightIdentity K L p q) : F.EnergyBound := by
  have bound (i : Fin n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : V,
      (∫ y in K, Tilt u y * F.X i y ^ 2) ≤ C * laplace K u := by
    let v : V := EuclideanSpace.single i 1
    obtain ⟨C,c,bd⟩ := uniform hK hL h g wgt v
    obtain ⟨s,t,conv⟩ := F.weak i
    refine ⟨C,c,fun u => ?_⟩
    let f := F.X i
    have m := tilt_mul hK (Lp.memLp f) u
    have d := conv _ m
    have id : (∫ y in K, Tilt u y * f y * f y) = ∫ y in K, Tilt u y * f y ^ 2 := by
      simp only [pow_two,mul_assoc]
    rw [id] at d
    have r := (d.const_mul 2).sub (tendsto_const_nhds (x := ∫ y in K, Tilt u y * f y ^ 2))
    rw [two_mul, add_sub_cancel_right] at r
    refine le_of_tendsto r ?_
    filter_upwards [t.eventually bd] with k hk
    have mf := h.increment_mem hK v (s k)
    have j : IntegrableOn (fun y => Tilt u y * f y * increment p v (s k) y) K volume :=
      m.integrable_mul mf
    have l := tilt_sq hK (Lp.memLp f) u
    refine le_trans ?_ (hk u)
    change 2 * (∫ y in K, Tilt u y * f y * increment p v (s k) y) -
      (∫ y in K, Tilt u y * f y ^ 2) ≤ _
    rw [← integral_const_mul, ← integral_sub (j.const_mul 2) l]
    apply setIntegral_mono_on ((j.const_mul 2).sub l) (tilt_sq hK mf u) hK.compact.measurableSet
    intro y _
    have pos : 0 ≤ Tilt u y := (Real.exp_pos _).le
    dsimp only [Pi.sub_apply]
    linarith only [mul_nonneg pos (sq_nonneg (f y - increment p v (s k) y))]
  choose C hc b using bound
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hc i),fun u => ?_⟩
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => tilt_sq hK (Lp.memLp (F.X i)) u), Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ => b i u)

theorem PhysicalPair.energy (F : PhysicalPair K L) (hK : Body K) (hL : Body L) :
    F.left.EnergyBound ∧ F.right.EnergyBound := by
  have first : ShiftFamily K F.A (reflect (reflect F.B)) F.p := by
    rw [show reflect (reflect F.B) = F.B by ext x; simp]
    exact F.first
  exact ⟨field_energy hK hL F.left F.first F.second F.weight,
    field_energy hL hK F.right F.second first F.weight.symm⟩

end Matheron.Surface
