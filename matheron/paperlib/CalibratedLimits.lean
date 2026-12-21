import FourReal

/-! Local statements for the positive ratio. Only sequences
with calibrated depths, convergent phases and paired chord profiles
are tested. The input frequencies are zeros of a single factor. -/
open Set MeasureTheory Filter Metric Matheron.Surface Matheron.Boundary Matheron.Liu
open scoped ENNReal Pointwise Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact.Facet
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Axes" => OrthonormalBasis (Fin 2) ℝ X
local notation "Frame" => (E ≃L[ℝ] (X × Y))
variable {K L P Q : Set E} {D : Set X} {hd : Body D} {n : X} {e : Frame} {b : C(E,ℝ)}
open Matheron.Contact.Oscillation
variable {δ M a : ℝ} {A : SideChart D n δ M} {B : SideChart D (-n) δ M}
    {v z : ℕ → V} {w : ℕ → ℂ} {h l : ℕ → ℝ} {d : ChordSides} {ρ : ℂ}

structure Opposed (A : SideChart D n δ M) (B : SideChart D (-n) δ M) : Prop where
  shear : A.chart.q = B.chart.q
  flip : B.chart.e 0 = -A.chart.e 0
  ab : A.chart.abscissa B.chart.p = 0
  ba : B.chart.abscissa A.chart.p = 0
  change : ∀ y, B.chart.abscissa y = -A.chart.abscissa y ∧
    B.chart.depth y = normalWidth D n - A.chart.depth y ∧
    A.chart.coords (A.chart.p+B.chart.p-y) = B.chart.coords y

structure Calibrated (K L : Set E) (e : Frame) (A : SideChart D n δ M)
    (B : SideChart D (-n) δ M) (a : ℝ) (z : ℕ → V) (w : ℕ → ℂ)
    (h l : ℕ → ℝ) (d : ChordSides) (ρ : ℂ) : Prop where
  zeros : FactoredZeros K L z
  pair : ChordPair A B a h l d
  bound : ChordBound D n h l
  profile : ∃ u ∈ Ioc (0:ℝ) 1, u*(d.left 1+d.right 1) < d.left u+d.right u ∧
    ClosedPhase d.domain d.graph
  offset : Tendsto (fun j => z j - w j • baseAxis e n) atTop (𝓝 0)
  unit : ∀ᶠ j in atTop, 0 < (w j).im ∧ (w j).im * h j = 1
  nonzero : ρ ≠ 0
  real_limit : ∃ x : ℝ, Tendsto (fun j => (w j).re) atTop (𝓝 x)
  amplitude : Tendsto (fun j => Real.exp (-(w j).re * normalWidth D n)) atTop (𝓝 ‖ρ‖)
  phase : Tendsto (fun j => Oscillation.E ((w j).im * normalWidth D n)) atTop (𝓝 (ρ/(‖ρ‖:ℂ)))

/-- The area identities are sufficient, though a proof can instead
supply the transverse Fourier limits on individual short segments. -/
def ComplexLimits (K L : Set E) (e : Frame) {D : Set X} (hd : Body D) (n : X) : Prop :=
  ∀ {δ M a : ℝ} (A : SideChart D n δ M) (B : SideChart D (-n) δ M),
    ‖n‖ = 1 → 0 < δ → Opposed A B →
    RegularPole D A.chart.p n → RegularPole D B.chart.p (-n) →
    a ∈ Ioo (0:ℝ) 1 → SupportRatio D A.chart.p B.chart.p n a → RealEnds K L e hd n →
    ∀ z w h l d ρ, Calibrated K L e A B a z w h l d ρ →
      (FourContacts K L e hd A B ∨ VerticalContacts K L z e hd A B) ∧
      ∀ t, FourWindows K L e A.chart B.chart a h l z w (normalWidth D n) ρ t

private theorem thin_zeros (zeros : FactoredZeros K L z) (k : ℕ → ℕ) :
    FactoredZeros K L (z ∘ k) := by
  obtain ⟨f,g,F,zero⟩ := zeros
  exact ⟨f,g,F,fun j => zero (k j)⟩

theorem ComplexLimits.lift (test : ComplexLimits K L e hd n)
    (unit : ‖n‖ = 1) (pd : 0 < δ) (opp : Opposed A B)
    (ra : RegularPole D A.chart.p n) (rb : RegularPole D B.chart.p (-n))
    (pa : a ∈ Ioo (0:ℝ) 1) (ratio : SupportRatio D A.chart.p B.chart.p n a)
    (real : RealEnds K L e hd n) (zeros : FactoredZeros K L z)
    (phases : PhaseSelection w (normalWidth D n)) (small : Tendsto v atTop (𝓝 0))
    {γ : ℝ} (pos : 0 < γ) (scale : ∀ᶠ j in atTop, z j = v j + w j • baseAxis e n ∧
      0 < (w j).im ∧ (w j).im * h j = γ ∧ h j * ‖w j‖ ≤ 1) : LiftPair K L z A B a h := by
  have le : γ ≤ 1 := by
    obtain ⟨i,_,pi,eq,hi⟩ := scale.exists
    have ph := pos_of_mul_pos_right (eq.trans_gt pos) pi.le
    rw [← eq,mul_comm]
    exact (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (Complex.abs_im_le_norm _)) ph.le).trans hi
  refine ⟨γ,⟨pos,le⟩,?_⟩
  intro k l d mono pair bound profile t
  obtain ⟨j,x,ρ,mj,nz,re,amp,phase⟩ := phases k mono
  have cmb := mono.comp mj
  have next := pair.subseq mj
  have sampled := thin_zeros zeros (k ∘ j)
  have cal : Calibrated K L e A B a (z ∘ (k ∘ j)) (w ∘ (k ∘ j))
      ((fun i => h (k i)/γ) ∘ j) (l ∘ j) d ρ := by
    refine ⟨sampled,next,?_,profile,?_,?_,nz,⟨x,re⟩,amp,phase⟩
    · obtain ⟨C,pC,up⟩ := bound
      exact ⟨C,pC,fun i => up (j i)⟩
    · apply (small.comp cmb.tendsto_atTop).congr'
      filter_upwards [cmb.tendsto_atTop.eventually scale] with i hi
      simp only [Function.comp_apply] at hi ⊢
      rw [hi.1,add_sub_cancel_right]
    filter_upwards [cmb.tendsto_atTop.eventually scale] with i hi
    simp only [Function.comp_apply] at hi ⊢
    exact ⟨hi.2.1,by rw [← mul_div_assoc,hi.2.2.1,div_self pos.ne']⟩
  obtain ⟨balance,physical⟩ := test A B unit pd opp ra rb pa ratio real _ _ _ _ _ _ cal
  have contacts := balance.elim id fun seg => seg.balance sampled
  obtain ⟨N,F,seed,ready⟩ := contacts.aligned pd ra rb pa.1 next
    (w := w ∘ (k ∘ j)) amp (physical t)
  exact ⟨j,ρ,N,F,mj,seed,ready⟩

end Matheron.Contact.Facet
