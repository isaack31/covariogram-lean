import CrossedVolumes
import FixedTest

/-! The selected zeros belong to a common factor. This supplies the
recurrence required by the vertical argument, before alignment. -/
open Set MeasureTheory Filter Matheron.Boundary
open scoped Topology
noncomputable section
namespace Matheron.Contact
open Matheron.Contact.Oscillation Liu
local notation "X" => EuclideanSpace ℝ (Fin 6)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "V" => (X →L[ℝ] ℂ)
local notation "Frame" => (X ≃L[ℝ] (Plane × Y))
variable {K L : Set X} {D : Set Plane} {hd : Body D} {n : Plane}
    {δ M a : ℝ} {A : SideChart D n δ M} {B : SideChart D (-n) δ M}
    {e : Frame} {h : ℕ → ℝ} {z : ℕ → V}

/-- Choose a sweep after the transverse frequency is known. Its seeds
must recur among the given frequencies. -/
def VerticalContacts (K L : Set X) (z : ℕ → V) (e : Frame) {D : Set Plane} (hd : Body D)
    {n : Plane} {δ M : ℝ} (A : SideChart D n δ M) (B : SideChart D (-n) δ M) : Prop :=
  RealContact K e D hd n ∧ RealContact K e D hd (-n) ∧
  RealContact L e D hd n ∧ RealContact L e D hd (-n) ∧
  ∀ᶠ ξ in 𝓝 (0:Y), ∃ (ρ p q : ℂ) (F : CapFrame X) (N : NormalSweep K Y ρ),
    p ≠ 0 ∧ (∃ᶠ j in atTop, F.seed j ∈ range z) ∧ VerticalLimits F N L
      (sec4 (e '' K) A.chart.p) (sec4 (e '' K) B.chart.p)
      (sec4 (e '' L) A.chart.p) (sec4 (e '' L) B.chart.p) p q ξ

theorem VerticalContacts.balance (c : VerticalContacts K L z e hd A B)
    (zeros : FactoredZeros K L z) : FourContacts K L e hd A B := by
  obtain ⟨ka,kb,la,lb,limits⟩ := c
  obtain ⟨f,g,fact,zero⟩ := zeros
  have eq : covariogram K = covariogram L := by
    apply (covariogram_iff_exponential_product ka.body la.body).mpr
    intro w
    simp only [fact.left,fact.right,neg_neg]
    ring
  apply FourContacts.by_segments eq ka kb la lb fact
  filter_upwards [limits] with ξ h
  obtain ⟨ρ,p,q,F,N,nz,hits,lim⟩ := h
  refine ⟨ρ,p,q,F,N,hits.mono ?_,nz,lim⟩
  rintro j ⟨i,hi⟩
  rw [← hi,zero]

/-- No prescribed phase or ratio of the two depth units is required.
The chart construction is tested only on calibrated subsequences. -/
def WindowLift (K L : Set X) (z : ℕ → V) {D : Set Plane} (hd : Body D) {n : Plane}
    {δ M : ℝ} (A : SideChart D n δ M) (B : SideChart D (-n) δ M)
    (a : ℝ) (h : ℕ → ℝ) : Prop :=
  ∃ (e : Frame) (v : ℕ → V) (w : ℕ → ℂ) (γ : ℝ), (FourContacts K L e hd A B ∨ VerticalContacts K L z e hd A B) ∧
    Tendsto v atTop (𝓝 0) ∧ 0 < γ ∧
    (∀ᶠ j in atTop, z j = v j + w j • baseAxis e n ∧
      0 < (w j).im ∧ (w j).im * h j = γ ∧ h j * ‖w j‖ ≤ 1) ∧
    ∀ (k : ℕ → ℕ) (l : ℕ → ℝ) (d : ChordSides) (x : ℝ) (ρ : ℂ),
    let r := fun j => h (k j)/γ
    let H := normalWidth D n
    StrictMono k → ChordPair A B a r l d → ChordBound D n r l →
    (∀ᶠ j in atTop, 0 < (w (k j)).im ∧ (w (k j)).im * r j = 1) →
    ρ ≠ 0 → Tendsto (fun j => (w (k j)).re) atTop (𝓝 x) →
    Tendsto (fun j => Real.exp (-(w (k j)).re*H)) atTop (𝓝 ‖ρ‖) →
    Tendsto (fun j => E ((w (k j)).im*H)) atTop (𝓝 (ρ/(‖ρ‖:ℂ))) →
    ∀ t, FourWindows K L e A.chart B.chart a r l (z ∘ k) (w ∘ k) H ρ t

theorem WindowLift.lift (input : WindowLift K L z hd A B a h)
    (pd : 0 < δ) (ra : RegularPole D A.chart.p n) (rb : RegularPole D B.chart.p (-n))
    (pa : 0 < a) (zeros : FactoredZeros K L z)
    (strip : ∀ (e : Frame) (v : ℕ → V) (w : ℕ → ℂ) (γ : ℝ),
      RealContact K e D hd n → RealContact L e D hd n → Tendsto v atTop (𝓝 0) → 0 < γ →
      (∀ᶠ j in atTop, z j = v j + w j • baseAxis e n ∧
        0 < (w j).im ∧ (w j).im * h j = γ ∧ h j * ‖w j‖ ≤ 1) →
      PhaseSelection w (normalWidth D n)) : LiftPair K L z A B a h := by
  obtain ⟨e,v,w,b,contacts,small,pos,scale,windows⟩ := input
  have contacts := contacts.elim id fun c => c.balance zeros
  have phases := strip e v w b contacts.ka contacts.la small pos scale
  have le : b ≤ 1 := by
    obtain ⟨i,_,pi,eq,hi⟩ := scale.exists
    have ph := pos_of_mul_pos_right (eq.trans_gt pos) pi.le
    rw [← eq,mul_comm]
    exact (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (Complex.abs_im_le_norm _)) ph.le).trans hi
  refine ⟨b,⟨pos,le⟩,?_⟩
  intro k l d mono pair bound _ t
  obtain ⟨j,x,ρ,mj,nz,re,amp,phase⟩ := phases k mono
  have cmb := mono.comp mj
  have unit : ∀ᶠ i in atTop, 0 < (w (k (j i))).im ∧
      (w (k (j i))).im * (h (k (j i))/b) = 1 := by
    filter_upwards [cmb.tendsto_atTop.eventually scale] with i hi
    simp only [Function.comp_apply] at hi
    exact ⟨hi.2.1,by rw [← mul_div_assoc,hi.2.2.1,div_self pos.ne']⟩
  obtain ⟨C,pC,up⟩ := bound
  have next := pair.subseq mj
  have data := windows (k ∘ j) (l ∘ j) d x ρ cmb next
    ⟨C,pC,fun i => up (j i)⟩ unit nz re amp phase t
  obtain ⟨N,F,seed,ready⟩ := contacts.aligned pd ra rb pa next
    (w := w ∘ (k ∘ j)) amp data
  exact ⟨j,ρ,N,F,mj,seed,ready⟩

end Matheron.Contact
