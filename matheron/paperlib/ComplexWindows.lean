import PairedSlabs
import VerticalProfiles

/-! The two families of complex limits use the same normalized charts.
The transverse tests recover the crossed volumes before the tangential
test uses them. -/
open Set MeasureTheory Filter Matheron.Boundary Matheron.Liu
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


theorem complex_limits (K L : Set X₆) (e : Frame) {D : Set X} (hd : Body D) (n : X) :
    ComplexLimits K L e hd n := by
  intro δ M a A B unit pd opp ra rb pa ratio real z w h l d ρ cal
  obtain ⟨N,c⟩ := cal.sweep real
  constructor
  · right
    apply cal.vertical pd ra rb pa.1 real c
    intro ξ
    dsimp only
    intro y
    have data := cal.slabs unit pd opp ra pa.2 ratio real (cal.vertical_input opp c ξ) y
    exact data.control pa.1 tendsto_const_nhds
  intro t
  let F := sweepFrame e A.chart B.chart l z
  let v := sweepOffset e n z w
  let H := normalWidth D n
  let ha := fun j => a*h j
  let la := fun j => a*l j
  let P := driftingEnds K e A.chart B.chart h l ha la (fun i => v i.1)
    (A.chart.sweepOrigin e) (windowCoeff w H)
  let Q := driftingEnds L e B.chart A.chart ha la h l (fun i => -v i.1)
    (B.chart.sweepOrigin e) (windowCoeff w H)
  obtain ⟨x,hx⟩ := cal.real_limit
  have sc := cal.pair.scales
  have weights := four_drift_weights real.ka.body.compact real.la.body.compact
    e A.chart B.chart h l ha la v (e.symm (A.chart.p,0)) (e.symm (B.chart.p,0))
    0 0 (windowCoeff w H) (by simp) (by simp) (by simp)
    cal.offset sc.small (sc.mul pa.1).small (fun y => ⟨_,windowCoeff_limit hx H y⟩)
  have noDrift : liftedDrift v 0 = (fun i => v i.1) := by
    funext i
    ext1 x
    simp [liftedDrift,point_apply]
  have trivialChar : fibreChar 0 = (fun _ => 1) := by
    funext u
    simp [fibreChar,point_apply]
  simp only [noDrift,smul_zero,neg_zero,trivialChar,map_one] at weights
  exact ⟨N,F,0,P,Q,fun _ => rfl,tendsto_const_nhds,
    fun y => (weights y).1,fun y => (weights y).2.1,fun y => (weights y).2.2.1,
    fun y => (weights y).2.2.2,cal.slabs unit pd opp ra pa.2 ratio real (cal.horizontal opp c t)⟩

end Matheron.Contact.Facet
