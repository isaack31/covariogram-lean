import RealPole
import PhaseSelection

/-! No support ratio below one can sustain simultaneous zeros
escaping a vertical strip along admissible physical scales. -/
open Set MeasureTheory Filter Matheron.Surface Matheron.Boundary
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (E ≃L[ℝ] (X × Y))

variable {K L : Set E} {D : Set X} {hd : Body D} {n : X} {z : ℕ → V} {s h : ℕ → ℝ}
    {U R b c δ M r : ℝ} {A : SideChart D n δ M} {B : SideChart D (-n) δ M}
    {e : Frame} {v : ℕ → V} {w : ℕ → ℂ} {d : ℝ}

/-- The bound may depend on the sequence. No a priori bound on the
real part or limiting value of a phase is assumed. -/
theorem RealContact.strip (ck : RealContact K e D hd n) (cl : RealContact L e D hd n)
    (pu : 0 < U) (hr : 2 ≤ R) (pb : 0 < b) (pc : 0 < c)
    (gap : 4*(1+c) < R*((1/8)*min (1/U) b)) (hn : ‖n‖ = 1)
    (pd : 0 < δ) (shear : A.chart.q = B.chart.q) (flip : B.chart.e 0 = -A.chart.e 0)
    (ra : RegularPole D A.chart.p n)
    (ratio : SupportRatio D A.chart.p B.chart.p n r) (lt : r < 1)
    (big : Tendsto s atTop atTop)
    (good : ∀ᶠ j in atTop, GoodScale (surface (Matheron.Surface.body hd)) U R n (s j) ∧
      b*Real.exp (-s j) ≤ h j ∧ h j ≤ c*Real.exp (-s j))
    (small : Tendsto v atTop (𝓝 0)) (pos : 0 < d)
    (scale : ∀ᶠ j in atTop, z j = v j + w j • baseAxis e n ∧
      0 < (w j).im ∧ (w j).im * h j = d ∧ h j * ‖w j‖ ≤ 1) :
    ∃ B : ℝ, ∀ᶠ j in atTop, exponentialTransform K (z j) = 0 →
      exponentialTransform L (-z j) = 0 → |(w j).re| ≤ B := by
  by_contra fail
  have large (i : ℕ) : ∃ j ≥ i, exponentialTransform K (z j) = 0 ∧
      exponentialTransform L (-z j) = 0 ∧ (i:ℝ) < |(w j).re| := by
    by_contra! no
    apply fail
    refine ⟨i,?_⟩
    filter_upwards [eventually_ge_atTop i] with j hj
    exact no j hj
  choose φ ge kills using large
  have late : Tendsto φ atTop atTop := tendsto_atTop_mono ge tendsto_id
  have grow : Tendsto (fun j => |(w (φ j)).re|) atTop atTop :=
    tendsto_atTop_mono (fun j => (kills j).2.2.le) tendsto_natCast_atTop_atTop
  have p : RealPole K L (z ∘ φ) D hd n (h ∘ φ) True :=
    ⟨e,v ∘ φ,w ∘ φ,d,ck,cl,small.comp late,pos,fun _ => grow,late.eventually scale⟩
  obtain ⟨j,hj⟩ := (RealPole.exclusion (s := s ∘ φ) pu hr pb pc gap hn pd shear flip ra
    (big.comp late) (late.eventually good) ratio lt (.inr trivial) p).exists
  exact hj ⟨(kills j).1,(kills j).2.1⟩

/-- Available before the paired profile is chosen. Its phase can
be extracted after any chosen subsequence of scales. -/
def PhasedPole (K L : Set E) (z : ℕ → V) (D : Set X) (hd : Body D) (n : X) (h : ℕ → ℝ) : Prop :=
  ∃ (e : Frame) (v : ℕ → V) (w : ℕ → ℂ) (d : ℝ),
    RealContact K e D hd n ∧ RealContact L e D hd n ∧
    Tendsto v atTop (𝓝 0) ∧ 0 < d ∧ PhaseSelection w (normalWidth D n) ∧
    ∀ᶠ j in atTop, z j = v j + w j • baseAxis e n ∧
      0 < (w j).im ∧ (w j).im * h j = d ∧ h j * ‖w j‖ ≤ 1

theorem RealPole.phases (p : RealPole K L z D hd n h)
    (pu : 0 < U) (hr : 2 ≤ R) (pb : 0 < b) (pc : 0 < c)
    (gap : 4*(1+c) < R*((1/8)*min (1/U) b)) (hn : ‖n‖ = 1)
    (pd : 0 < δ) (shear : A.chart.q = B.chart.q) (flip : B.chart.e 0 = -A.chart.e 0)
    (ra : RegularPole D A.chart.p n)
    (ratio : SupportRatio D A.chart.p B.chart.p n r) (lt : r < 1)
    (big : Tendsto s atTop atTop)
    (good : ∀ᶠ j in atTop, GoodScale (surface (Matheron.Surface.body hd)) U R n (s j) ∧
      b*Real.exp (-s j) ≤ h j ∧ h j ≤ c*Real.exp (-s j))
    (zeros : ∀ j, exponentialTransform K (z j) = 0 ∧ exponentialTransform L (-z j) = 0) :
    PhasedPole K L z D hd n h := by
  obtain ⟨e,v,w,d,ck,cl,small,pos,_,scale⟩ := p
  obtain ⟨M,bd⟩ := ck.strip cl pu hr pb pc gap hn pd shear flip ra ratio lt
    big good small pos scale
  exact ⟨e,v,w,d,ck,cl,small,pos,phase_selection _ (B := M)
    (bd.mono fun j h => h (zeros j).1 (zeros j).2),scale⟩

end Matheron.Contact
