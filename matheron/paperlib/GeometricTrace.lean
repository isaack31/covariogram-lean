import BoundaryShell
import StripIntegrals

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal Pointwise
noncomputable section
namespace Matheron.Surface
open Tails
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "S" => sphere (0 : V) 1
local notation "P" => V × ℝ
variable {K : Set (EuclideanSpace ℝ (Fin n))}


namespace BoundaryFrame
variable {hK : Body K} (B : BoundaryFrame hK)

def coordinate (i : Fin n) : C(S,ℝ) := ⟨fun u => B.point u i, by fun_prop⟩

/-- Symmetric part of q dS(q) times Lebesgue measure in depth. -/
def trace : LayerTrace n where
  pos i := (B.part (B.coordinate i)).cylinder
  neg i := (B.part (-B.coordinate i)).cylinder
  upper i := (B.part (B.coordinate i)).strip
  lower i := (B.part (-B.coordinate i)).strip

theorem trace_flux (i : Fin n) (v : V) :
    flux B.trace i v = ∫ u, B.point u i * |⟪B.dir u,v⟫| ∂B.law := by
  simp only [flux, trace, Shell.window]
  exact B.signed_test (B.coordinate i) (g := fun w => |⟪w,v⟫|) (by fun_prop)
    (fun u => by simp [inner_neg_left])

theorem normal_test (ψ : C(V,ℝ)) :
    (∫ u, ⟪B.point u,B.dir u⟫ * ψ (B.dir u) ∂B.law) =
      areaTest (surface (body hK)) (ψ * hK.support 0) := by
  rw [areaTest_surface, ← B.image, integral_map (f := fun u : S => (ψ * hK.support 0) u.val) B.meas.aemeasurable
    (((ψ * hK.support 0).continuous.comp continuous_subtype_val).aestronglyMeasurable)]
  apply integral_congr_ae
  filter_upwards [B.contact] with u hu
  rw [dir, hu, ContinuousMap.mul_apply, mul_comm]

theorem trace_eval (b : Cutoff) (ψ : C(V,ℝ)) (odd : Antisymmetric ψ) :
    B.trace.eval b ψ = (∫ s in Ioi (0 : ℝ), depthKernel b s) *
      areaTest (surface (body hK)) (ψ * hK.support 0) := by
  let f := fun (i : Fin n) (u : S) => B.point u i * (ψ (B.dir u) * B.dir u i)
  have int (i : Fin n) : Integrable (f i) B.law :=
    B.weighted_integrable (g := fun v => ψ v * v i) (by fun_prop) (B.coordinate i)
  have term (i : Fin n) :
      (∫ p, layerTest b ψ i p ∂B.trace.pos i) - (∫ p, layerTest b ψ i p ∂B.trace.neg i) =
      (∫ s in Ioi (0:ℝ), depthKernel b s) * ∫ u, f i u ∂B.law := by
    simp only [trace, Shell.eval, ← mul_sub]
    congr 1
    exact B.signed_test (B.coordinate i) (g := fun v => ψ v * v i)
      (by fun_prop) (fun u => by simp [odd u])
  rw [LayerTrace.eval, ← B.normal_test ψ]
  simp_rw [term]
  rw [← Finset.mul_sum, ← integral_finsetSum _ (fun i _ => int i)]
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  rw [PiLp.inner_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.inner_apply]
  change B.point u i * (ψ (B.dir u) * B.dir u i) = B.point u i * B.dir u i * ψ (B.dir u)
  ring

end BoundaryFrame

end Matheron.Surface
