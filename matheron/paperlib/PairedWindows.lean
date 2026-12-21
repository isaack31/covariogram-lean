import DepthChange
import TiltedFields
import WindowWeights
import RealStrip
import FibreSupport
import AlignedSweep

/-! Reconstruction after the true normal depth and the common phase
have been selected. The chart input has no section limits. -/
open Set MeasureTheory Filter Matheron.Boundary
open scoped Topology RealInnerProductSpace ComplexConjugate
noncomputable section
namespace Matheron.Contact
open Tangential Matheron.Contact.Oscillation Liu
local notation "X" => EuclideanSpace ℝ (Fin 6)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "V" => (X →L[ℝ] ℂ)
local notation "Frame" => (X ≃L[ℝ] (Plane × Y))

/-- Once the two planar limits are known, a subsequent thinning may
depend on the test segment. -/
def LiftPair (K L : Set X) (z : ℕ → V) {D : Set Plane} {n : Plane} {δ M : ℝ}
    (A : SideChart D n δ M) (B : SideChart D (-n) δ M) (a : ℝ) (h : ℕ → ℝ) : Prop :=
  ∃ γ ∈ Ioc (0:ℝ) 1, ∀ (k : ℕ → ℕ) (l : ℕ → ℝ) (d : ChordSides),
    StrictMono k → ChordPair A B a (fun j => h (k j)/γ) l d →
    ChordBound D n (fun j => h (k j)/γ) l →
    (∃ u ∈ Ioc (0:ℝ) 1, u*(d.left 1+d.right 1) < d.left u+d.right u ∧
      ClosedPhase d.domain d.graph) →
    ∀ t : ℝ, ∃ (j : ℕ → ℕ) (ρ : ℂ) (N : NormalSweep K Y ρ) (F : CapFrame X),
      StrictMono j ∧ (∀ i, F.seed i = z (k (j i))) ∧ AlignedData F N L d a t

variable {K L : Set X} {D : Set Plane} {hd : Body D} {n : Plane}
    {δ M a γ : ℝ} {A : SideChart D n δ M} {B : SideChart D (-n) δ M}
    {e : Frame} {h l : ℕ → ℝ} {z v : ℕ → V} {w : ℕ → ℂ} {d : ChordSides}

theorem RealContact.fields (c : RealContact K e D hd n)
    (pd : 0 < δ) (reg : RegularPole D A.chart.p n)
    (sc : ThinScales h l) (lim : A.Converges h l d) :
    Body (sec4 (e '' K) A.chart.p) ∧ PoleLimits (e '' K) A.chart h l d := by
  obtain ⟨body,proj,p,pos,face,avg⟩ := c
  have eq : A.chart.p = p := face _ A.pole
    (sub_eq_zero.mp ((A.depth A.chart.p).symm.trans (by simp [ArcChart.depth]))).symm
  subst p
  subst D
  exact ⟨fibre_body e body pos,
    pole_limits_of_tilt (body.compact.image e.continuous) hd pd reg avg sc lim⟩

/-- The order of the poles for the second body is reversed. Only
two scalar equalities are needed on the four limiting sections. -/
structure FourContacts (K L : Set X) (e : Frame) {D : Set Plane} (hd : Body D) {n : Plane}
    {δ M : ℝ} (A : SideChart D n δ M) (B : SideChart D (-n) δ M) : Prop where
  ka : RealContact K e D hd n
  kb : RealContact K e D hd (-n)
  la : RealContact L e D hd n
  lb : RealContact L e D hd (-n)
  front : fibreVolume (e '' K) A.chart.p = fibreVolume (e '' L) B.chart.p
  rear : fibreVolume (e '' K) B.chart.p = fibreVolume (e '' L) A.chart.p

def FourWindows (K L : Set X) (e : Frame) (A B : ArcChart)
    (a : ℝ) (h l : ℕ → ℝ) (z : ℕ → V) (w : ℕ → ℂ) (H : ℝ) (ρ : ℂ) (t : ℝ) : Prop :=
  ∃ (N : NormalSweep K Y ρ) (F : CapFrame X) (δ : ℕ → ℝ) (P Q : Ends),
    (∀ i, F.seed i = z i) ∧ Tendsto δ atTop (𝓝 0) ∧
    LocalWeight (e '' K) A h l P.upper ∧
    LocalWeight (e '' K) B (fun i => a*h i) (fun i => a*l i) P.lower ∧
    LocalWeight (e '' L) B (fun i => a*h i) (fun i => a*l i) Q.upper ∧
    LocalWeight (e '' L) A h l Q.lower ∧
    ∀ y, PhysicalSweep F N L a t P Q δ
      (fun j => (Real.exp (-(w j).re*H):ℂ) * E (N.rate j * N.width j)) y

theorem FourContacts.aligned (c : FourContacts K L e hd A B) (pd : 0 < δ)
    (ra : RegularPole D A.chart.p n) (rb : RegularPole D B.chart.p (-n)) (pa : 0 < a)
    (pair : ChordPair A B a h l d) {H t : ℝ} {ρ : ℂ}
    (amp : Tendsto (fun j => Real.exp (-(w j).re*H)) atTop (𝓝 ‖ρ‖))
    (data : FourWindows K L e A.chart B.chart a h l z w H ρ t) :
    ∃ (N : NormalSweep K Y ρ) (F : CapFrame X),
      (∀ i, F.seed i = z i) ∧ AlignedData F N L d a t := by
  obtain ⟨N,F,b,P,Q,seed,small,p,q,s,r,charts⟩ := data
  have sc := pair.scales.mul pa
  obtain ⟨body,fa⟩ := c.ka.fields pd ra pair.scales pair.first
  obtain ⟨body',fb⟩ := c.kb.fields pd rb sc pair.second
  have ga := (c.la.fields pd ra pair.scales pair.first).2
  have gb := (c.lb.fields pd rb sc pair.second).2
  have k := c.ka.body.compact.image e.continuous
  have m := c.la.body.compact.image e.continuous
  refine ⟨N,F,seed,_,_,0,0,1,1,b,_,P,Q,body,body'.compact,one_ne_zero,small,amp,
    ?_,?_,?_,?_,charts⟩
  · simpa [Fibre.laplace,fibreVolume,setIntegral_const,Complex.real_smul] using p.limit k fa
  · simpa [Fibre.laplace,fibreVolume,setIntegral_const,Complex.real_smul] using q.limit k fb
  · have eq := s.limit m gb
    rw [← c.front] at eq
    simpa [Fibre.laplace,fibreVolume,setIntegral_const,Complex.real_smul] using eq
  have eq := r.limit m ga
  rw [← c.rear] at eq
  simpa [Fibre.laplace,fibreVolume,setIntegral_const,Complex.real_smul] using eq

end Matheron.Contact
