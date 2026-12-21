import CalibratedLimits
import SweepFrame
import FourierTraces
import WindowSamples

/-! The two improper profiles and the four local character limits
use a common calibrated pair of charts. The first coefficient is
nonzero by the strict bend retained in the profile selection. -/
open Set MeasureTheory Filter Matheron.Boundary
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact.Facet
open Tangential Matheron.Contact.Oscillation
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "X₆" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (X₆ →L[ℝ] ℂ)
local notation "Frame" => (X₆ ≃L[ℝ] (X × Y))
variable {K L : Set X₆} {D : Set X} {hd : Body D} {n : X} {e : Frame}
  {δ M a : ℝ} {A : SideChart D n δ M} {B : SideChart D (-n) δ M}
  {z : ℕ → V} {w : ℕ → ℂ} {h l : ℕ → ℝ} {d : ChordSides} {ρ : ℂ}
  {N : NormalSweep K Y ρ}

theorem Calibrated.vertical (cal : Calibrated K L e A B a z w h l d ρ)
    (pd : 0 < δ) (ra : RegularPole D A.chart.p n) (rb : RegularPole D B.chart.p (-n))
    (pa : 0 < a) (real : RealEnds K L e hd n)
    (c : SweepCalibration N e n (normalWidth D n) h l w)
    (tails : ∀ ξ : Y,
      let H := normalWidth D n
      let v := fun j => z j - w j • baseAxis e n
      let F := sweepFrame e A.chart B.chart l z
      let ha := fun j => a*h j
      let la := fun j => a*l j
      let u := liftedDrift v (N.lift ξ)
      let P := driftingEnds K e A.chart B.chart h l ha la u
        (e.symm (A.chart.p,0)) (windowCoeff w H)
      let Q := driftingEnds L e B.chart A.chart ha la h l (-u)
        (e.symm (B.chart.p,0)) (windowCoeff w H)
      VerticalTails F N L a P Q
        (fun j => (Real.exp (-(w j).re*H):ℂ) * E (N.rate j * N.width j)) ξ) :
    VerticalContacts K L z e hd A B := by
  obtain ⟨u,hu,bend,phase⟩ := cal.profile
  have one := phase.supported.improper zero_lt_one
  have small := phase.supported.improper pa
  have live := d.graph_nonzero phase hu bend one
  have sc := cal.pair.scales
  have sc' := sc.mul pa
  have ka := real.ka.fields pd ra sc cal.pair.first
  have kb := real.kb.fields pd rb sc' cal.pair.second
  have la := real.la.fields pd ra sc cal.pair.first
  have lb := real.lb.fields pd rb sc' cal.pair.second
  have k := real.ka.body.compact
  have m := real.la.body.compact
  obtain ⟨x,hx⟩ := cal.real_limit
  let F := sweepFrame e A.chart B.chart l z
  have hits : ∀ᶠ j in atTop, F.seed j ∈ range z :=
    Eventually.of_forall fun j => ⟨j,rfl⟩
  refine ⟨real.ka,real.kb,real.la,real.lb,Eventually.of_forall fun ξ => ?_⟩
  refine ⟨ρ,phase.supported.H 1 0,phase.supported.H a 0,F,N,live,hits.frequently,?_⟩
  have weights := four_drift_weights k m e A.chart B.chart h l
    (fun j => a*h j) (fun j => a*l j) (fun j => z j - w j • baseAxis e n)
    (e.symm (A.chart.p,0)) (e.symm (B.chart.p,0)) (N.lift ξ) ξ
    (windowCoeff w (normalWidth D n)) (by simp) (by simp) (c.vertical ξ)
    cal.offset sc.small sc'.small (fun y => ⟨_,windowCoeff_limit hx (normalWidth D n) y⟩)
  exact vertical_of_weights (k.image e.continuous) (m.image e.continuous)
    ka kb la lb phase pa one small (N.offset_limit cal.amplitude) weights (tails ξ)

end Matheron.Contact.Facet
