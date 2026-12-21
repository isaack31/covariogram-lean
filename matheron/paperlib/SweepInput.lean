import CalibratedLimits
import SweepFrame
import WindowSamples

/-! The two physical rows at a fixed pair of projected contacts.
The path direction is independent of the slope used to cut the slabs.
An offset may converge to a different covector at each testing point. -/
open Set MeasureTheory Filter Matheron.Boundary Matheron.Liu
open scoped Topology RealInnerProductSpace unitInterval
noncomputable section
namespace Matheron.Contact.Facet
open Tangential
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "X₆" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (X₆ →L[ℝ] ℂ)
local notation "Frame" => (X₆ ≃L[ℝ] (X × Y))
variable {K L : Set X₆} {D : Set X} {hd : Body D} {n : X} {e : Frame}
  {δ M a : ℝ} {A : SideChart D n δ M} {B : SideChart D (-n) δ M}
  {z : ℕ → V} {w : ℕ → ℂ} {h l : ℕ → ℝ} {d : ChordSides} {ρ : ℂ}
  {N : NormalSweep K Y ρ}

def sweepOffset (e : Frame) (n : X) (z : ℕ → V) (w : ℕ → ℂ) (j : ℕ) : V :=
  z j - w j • baseAxis e n

def verticalOffset (N : NormalSweep K Y ρ) (e : Frame) (n : X) (z : ℕ → V)
    (w : ℕ → ℂ) (ξ : Y) (i : Input) : V :=
  sweepOffset e n z w i.1 + (i.2.1:ℝ) • point (N.lift ξ) 0

structure SweepInput (N : NormalSweep K Y ρ) (e : Frame)
    (A : SideChart D n δ M) (B : SideChart D (-n) δ M)
    (h l : ℕ → ℝ) (z : ℕ → V) (w : ℕ → ℂ) (v : Input → V)
    (dir : ℕ → X₆) (t : ℝ) : Prop where
  calibration : SweepCalibration N e n (normalWidth D n) h l w
  limit : ∀ y : Point, ∃ u : V, Tendsto v (near y) (𝓝 u)
  phases : ∀ y : Point, ∀ᶠ i in near y,
    let F := sweepFrame e A.chart B.chart l z
    let argValue := F.argument N dir i.1 i.2.1 i.2.2
    let b := -windowCoeff w (normalWidth D n) i
    let s := slope 0 t i
    argValue = sweepAxis e A.chart (v i) b (h i.1) (l i.1) s ∧
      -argValue = sweepAxis e B.chart (-(v i)) b (h i.1) (l i.1) s

namespace Calibrated
variable (cal : Calibrated K L e A B a z w h l d ρ)
include cal

theorem high_im : Tendsto (fun j => (w j).im) atTop atTop := by
  have inv : Tendsto (fun j => (h j)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨cal.pair.scales.small,Eventually.of_forall cal.pair.scales.height⟩)
  apply inv.congr'
  filter_upwards [cal.unit] with j hj
  apply mul_right_cancel₀ (cal.pair.scales.height j).ne'
  exact (inv_mul_cancel₀ (cal.pair.scales.height j).ne').trans hj.2.symm

/-- The first real contact alone fixes the width of the ambient sweep. -/
theorem sweep (real : RealEnds K L e hd n) :
    ∃ N : NormalSweep K Y ρ, SweepCalibration N e n (normalWidth D n) h l w := by
  have unit : ‖n‖ = 1 := A.normal ▸ A.chart.e.norm_eq_one 1
  exact calibrated_sweep real.ka.body hd real.ka.proj unit cal.pair.scales cal.high_im cal.phase

theorem offset_near (y : Point) :
    Tendsto (fun i : Input => sweepOffset e n z w i.1) (near y) (𝓝 0) :=
  cal.offset.comp tendsto_fst

theorem vertical_limit (N : NormalSweep K Y ρ) (ξ : Y) (y : Point) :
    Tendsto (verticalOffset N e n z w ξ) (near y) (𝓝 ((y.1:ℝ) • point (N.lift ξ) 0)) := by
  have path : Tendsto (fun i : Input => (i.2.1:ℝ) • point (N.lift ξ) 0)
      (near y) (𝓝 ((y.1:ℝ) • point (N.lift ξ) 0)) :=
    (show Continuous (fun p : Point => (p.1:ℝ) • point (N.lift ξ) 0) by fun_prop).continuousAt.tendsto.comp
      tendsto_snd
  have lim := (cal.offset_near y).add path
  rw [zero_add] at lim
  exact lim

theorem horizontal (opp : Opposed A B)
    (c : SweepCalibration N e n (normalWidth D n) h l w) (t : ℝ) :
    SweepInput N e A B h l z w (fun i => sweepOffset e n z w i.1)
      (fun j => t • (sweepFrame e A.chart B.chart l z).tangent j) t := by
  refine ⟨c,fun y => ⟨0,cal.offset_near y⟩,?_⟩
  intro y
  have fst : Tendsto (fun i : Input => i.1) (near y) atTop := tendsto_fst
  filter_upwards [fst.eventually cal.unit] with i hi
  have seed : z i.1 = sweepOffset e n z w i.1 + w i.1 • baseAxis e n :=
    (sub_add_cancel _ _).symm
  simpa only [windowCoeff,neg_sub,Tangential.slope,Pi.zero_apply,zero_add] using
    c.phases A.chart B.chart A.normal B.normal opp.shear opp.flip z i.1
      (cal.pair.scales.width i.1) hi.2 (sweepOffset e n z w i.1) seed t i.2.1 i.2.2

/-- Only the pointwise phase identity is applied to an auxiliary shifted
seed. The CapFrame in the conclusion still has the original seeds z. -/
theorem vertical_input (opp : Opposed A B)
    (c : SweepCalibration N e n (normalWidth D n) h l w) (ξ : Y) :
    SweepInput N e A B h l z w (verticalOffset N e n z w ξ) (fun _ => N.lift ξ) 0 := by
  refine ⟨c,fun y => ⟨_,cal.vertical_limit N ξ y⟩,?_⟩
  intro y
  have fst : Tendsto (fun i : Input => i.1) (near y) atTop := tendsto_fst
  filter_upwards [fst.eventually cal.unit] with i hi
  let shifted (j : ℕ) := z j + (i.2.1:ℝ) • point (N.lift ξ) 0
  have seed : shifted i.1 = verticalOffset N e n z w ξ i + w i.1 • baseAxis e n := by
    unfold shifted verticalOffset sweepOffset
    abel
  have both := c.phases A.chart B.chart A.normal B.normal opp.shear opp.flip shifted i.1
    (cal.pair.scales.width i.1) hi.2 (verticalOffset N e n z w ξ i) seed 0 i.2.1 i.2.2
  have trivialPoint (u : ℝ) : u • point (0:X₆) 0 = (0:V) := by
    ext1 x
    simp [point_apply]
  simpa only [CapFrame.argument,sweepFrame,shifted,zero_smul,trivialPoint,add_zero,windowCoeff,neg_sub,Tangential.slope,Pi.zero_apply,mul_zero,zero_add] using both

end Calibrated
end Matheron.Contact.Facet
