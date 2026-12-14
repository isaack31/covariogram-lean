import ShiftField
import Radial

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron.Surface
variable {n : ℕ} {K L : Set (EuclideanSpace ℝ (Fin n))}
local notation "V" => EuclideanSpace ℝ (Fin n)
variable {A B : C(EuclideanSpace ℝ (Fin n),ℝ)}
    {p q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}

/-- Real vector field on the actual body, specified in coordinates in L².
Each component is a weak limit of increments of the given inverse. -/
structure PhysicalField (K : Set V) (p : V → V → ℝ) (D : C(V,V)) where
  X : Fin n → Lp ℝ 2 (volume.restrict K)
  weak : ∀ i, ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝[>] 0) ∧
    ∀ φ : V → ℝ, MemLp φ 2 (volume.restrict K) →
      Tendsto (fun k => ∫ y in K, φ y * increment p (EuclideanSpace.single i 1) (s k) y)
        atTop (𝓝 (∫ y in K, φ y * X i y))
  moment : ∀ i x, (∫ y in K, Tilt x y * X i y) = laplace K x * D x i

theorem physical_field (hK : Body K) (hL : Body L)
    (h : ShiftFamily K A B p) (g : ShiftFamily L A (reflect B) q)
    (wgt : WeightIdentity K L p q) (a : ContDiff ℝ 1 A) (b : ContDiff ℝ 1 B) :
    Nonempty (PhysicalField K p (derivativeField (A-B) (smooth_diff a b))) := by
  choose s X t conv m using fun i : Fin n =>
    h.field hK hL g wgt a b (EuclideanSpace.single i 1)
  exact ⟨X,fun i => ⟨s i,t i,conv i⟩,fun i x => by
    simpa [EuclideanSpace.inner_single_right] using m i x⟩

variable {D : C(EuclideanSpace ℝ (Fin n),EuclideanSpace ℝ (Fin n))}

/-- Projection of the normalized, exponentially weighted field. -/
def PhysicalField.mean (F : PhysicalField K p D) (x v : V) : ℝ :=
  (∫ y in K, ∑ i, v i * (Tilt x y * F.X i y)) / laplace K x

theorem PhysicalField.projection (F : PhysicalField K p D) (hK : Body K) (x v : V) :
    F.mean x v = ⟪D x, v⟫ := by
  unfold mean
  have hi (i : Fin n) : IntegrableOn (fun y => v i * (Tilt x y * F.X i y)) K volume :=
    ((tilt_memLp hK x).integrable_mul (Lp.memLp (F.X i))).const_mul _
  rw [integral_finsetSum _ (fun i _ => hi i), div_eq_iff (hK.laplace_pos x).ne',
    PiLp.inner_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, F.moment,Real.inner_apply]
  ring

def PhysicalField.radial (F : PhysicalField K p D) (b : Cutoff) (t : ℝ) (v : V) : ℝ :=
  ∫ r in (0 : ℝ)..1, b r * F.mean (t • (r • v)) v

theorem PhysicalField.radial_eq (F : PhysicalField K p D) (hK : Body K)
    (b : Cutoff) (t : ℝ) (v : V) : F.radial b t v = radialMean D b t v := by
  simp only [PhysicalField.radial, F.projection hK]
  rfl

end Matheron.Surface
