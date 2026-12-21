import SweepInput
import SlabChords
import SlabEnds
import SlabEstimates

/-! Reconstruction for either a transverse or a tangential test.
The two physical rows have the same normal scale and opposite poles. -/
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


theorem Calibrated.slabs (cal : Calibrated K L e A B a z w h l d ρ)
    (unit : ‖n‖ = 1) (pd : 0 < δ) (opp : Opposed A B)
    (ra : RegularPole D A.chart.p n) (lt : a < 1)
    (ratio : SupportRatio D A.chart.p B.chart.p n a) (real : RealEnds K L e hd n)
    {v : Input → V} {dir : ℕ → X₆} {t : ℝ}
    (input : SweepInput N e A B h l z w v dir t) (y : Point) :
    let H := normalWidth D n
    let F := sweepFrame e A.chart B.chart l z
    let ha := fun j => a*h j
    let la := fun j => a*l j
    let P := driftingEnds K e A.chart B.chart h l ha la v
      (A.chart.sweepOrigin e) (windowCoeff w H)
    let Q := driftingEnds L e B.chart A.chart ha la h l (-v)
      (B.chart.sweepOrigin e) (windowCoeff w H)
    PhysicalSweepAlong dir F N L a t P Q 0
      (fun j => (Real.exp (-(w j).re*H):ℂ) * E (N.rate j * N.width j)) y := by
  intro H F ha la P Q
  have pos : 0 < H := (middle_chord hd unit).1
  have sc := cal.pair.scales
  have flip (p : X) : B.chart.abscissa p = -A.chart.abscissa p := (opp.change p).1
  have rev (p : X) : A.chart.abscissa p = -B.chart.abscissa p := by rw [flip,neg_neg]
  have ba (p : X) : B.chart.depth p = H - A.chart.depth p := (opp.change p).2.1
  have ab (p : X) : A.chart.depth p = H - B.chart.depth p := by rw [ba,sub_sub_cancel]
  obtain ⟨C,pC,env⟩ := cal.bound.two_ends hd unit pd opp.shear opp.flip ra ratio lt
    opp.ab ba sc.height sc.width
  have k := real.ka.body
  have m := real.la.body
  obtain ⟨u,hv⟩ := input.limit y
  obtain ⟨r,lim⟩ := cal.real_limit
  obtain ⟨R,J,pR,bd⟩ := paired_slab_bounds k.compact m.compact e
    (A.chart.sweepOrigin e) (B.chart.sweepOrigin e) A.chart B.chart hv
    (windowCoeff_limit lim H y).neg
  let W (i : Input) := H / h i.1
  have high : Tendsto W (near y) atTop := by
    have inv : Tendsto (fun j => (h j)⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
        ⟨sc.small,Eventually.of_forall sc.height⟩)
    simp only [W,div_eq_mul_inv]
    exact (inv.const_mul_atTop pos).comp tendsto_fst
  let s := Tangential.slope 0 t
  let b := fun i => -windowCoeff w H i
  let row (i : Input) := A.chart.oblique K e (sc.height i.1) (sc.width i.1)
    (s i) (v i) (b i)
  let other (i : Input) := B.chart.oblique L e (sc.height i.1) (sc.width i.1)
    (s i) (-v i) (b i)
  refine ⟨8/9,C,R,J,by constructor <;> norm_num,pC.le,pR,W,row,other,high,?_⟩
  have fst : Tendsto (fun i : Input => i.1) (near y) atTop := tendsto_fst
  filter_upwards [bd,input.phases y,fst.eventually cal.unit] with i bound links hi
  have ph := sc.height i.1
  have pl := sc.width i.1
  have first := A.chart.oblique_chords B.chart k real.ka.proj A.pole B.pole ph pl
    (t := s i) (v i) (b i) opp.ab ba bound.1 (env i.1)
  have last := B.chart.oblique_chords A.chart m real.lb.proj B.pole A.pole ph pl
    (t := s i) (-v i) (b i) opp.ba ab bound.2 (q := (8:ℝ)/9) (C := C) (by
      intro p hp
      rw [flip,neg_div,abs_neg,min_comm]
      exact env i.1 p hp)
  have eq : N.rate i.1 * N.width i.1 = W i := by
    rw [input.calibration.product]
    apply mul_right_cancel₀ ph.ne'
    rw [show W i = H/h i.1 from rfl,div_mul_cancel₀ _ ph.ne',mul_right_comm,hi.2,one_mul]
  refine ⟨first,last,?_,?_,?_,?_⟩
  · rw [input.calibration.scale]
    exact A.chart.oblique_coordinates K e ph pl (s i) (v i) (b i) links.1
  · rw [input.calibration.scale]
    exact B.chart.oblique_coordinates L e ph pl (s i) (-v i) (b i) links.2
  · rw [eq]
    exact A.chart.oblique_weights e k.compact B.chart pos rev ab
      (f := h) (g := l) (r := ha) (s := la) v w i ph pl 1 a (s i)
      (one_mul _).symm (one_mul _).symm rfl rfl
  · rw [eq]
    exact B.chart.oblique_weights e m.compact A.chart pos flip ba
      (f := ha) (g := la) (r := h) (s := l) (-v) w i ph pl a 1 (s i)
      rfl rfl (one_mul _).symm (one_mul _).symm

end Matheron.Contact.Facet
