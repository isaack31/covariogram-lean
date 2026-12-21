import CanonicalFive
import PhysicalBounds

/-! Reconstruction for a normal sweep. All chart assumptions concern
individual points, sections and the Jacobian. No identity for a truncated
or full transform, and no smallness of an integral remainder, is assumed. -/
open Set MeasureTheory Filter Real
open scoped Topology ComplexConjugate
noncomputable section
namespace Matheron.Contact.Tangential

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {K L : Set X} {ρ : ℂ} {N : NormalSweep K E ρ} {F : CapFrame X}
    {a t : ℝ} {D G : Ends} {δ : ℕ → ℝ} {off : ℕ → ℂ}

/-- The two charts share a physical height, tilt and offset.
The second chart is evaluated at the negative of the argument. -/
def PhysicalSweepAlong (dir : ℕ → X) (F : CapFrame X) (N : NormalSweep K E ρ) (L : Set X)
    (a t : ℝ) (D G : Ends) (δ : ℕ → ℝ) (off : ℕ → ℂ) (y : Point) : Prop :=
  ∃ q C B J : ℝ, q ∈ Ico (0:ℝ) 1 ∧ 0 ≤ C ∧ 0 ≤ B ∧
  ∃ (W : Input → ℝ) (A A' : Input → SlabChart), Tendsto W (near y) atTop ∧
    ∀ᶠ i in near y,
      let v := F.argument N dir i.1 i.2.1 i.2.2
      let u := slope δ t i
      ChordChart (A i) (W i) u q C B J ∧ ChordChart (A' i) (W i) u q C B J ∧
      (A i).Coordinates K v (F.first i.1) (N.scale i.1) ∧
      (A' i).Coordinates L (-v) (F.second i.1) (N.scale i.1) ∧
      (A i).EndWeights packFive (W i) 1 a u (off i.1) i.2.2 (D.upper i) (D.lower i) ∧
      (A' i).EndWeights packFive (W i) a 1 u (off i.1) i.2.2 (G.upper i) (G.lower i)

def PhysicalSweep (F : CapFrame X) (N : NormalSweep K E ρ) (L : Set X)
    (a t : ℝ) (D G : Ends) (δ : ℕ → ℝ) (off : ℕ → ℂ) (y : Point) : Prop :=
  PhysicalSweepAlong (fun j => t • F.tangent j) F N L a t D G δ off y

theorem PhysicalSweepAlong.control {dir : ℕ → X} {y : Point}
    (h : PhysicalSweepAlong dir F N L a t D G δ off y) (ha : 0 < a) (hδ : Tendsto δ atTop (𝓝 0)) :
    MiddleControl (near y) (fun w : Window Input =>
      let i := w.2.2
      F.pair N L i.1 (F.argument N dir i.1 i.2.1 i.2.2) -
        (D.approx δ 1 a t off w,G.approx δ a 1 t off w)) := by
  obtain ⟨q,C,B,J,hq,hc,hb,W,A,A',large,data⟩ := h
  have ht : 0 ≤ 1 + |t| := by positivity
  have tilt : ∀ᶠ i in near y, |slope δ t i| ≤ 1 + |t| := by
    have d : Tendsto (fun i : Input => δ i.1) (near y) (𝓝 0) := hδ.comp tendsto_fst
    filter_upwards [d.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with i hi
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · simpa only [dist_zero_right,Real.norm_eq_abs] using
        (show dist (δ i.1) 0 < 1 from hi).le
    rw [abs_mul,abs_of_nonneg i.2.1.2.1]
    exact mul_le_of_le_one_left (abs_nonneg _) i.2.1.2.2
  obtain ⟨M,hm,valid⟩ := chart_of_chords hq hc ht hb
  refine ⟨q,M,J,hq.2,hm,W,A,A',?_⟩
  refine (show ∀ᶠ R : ℝ in atTop, ∀ᶠ m : ℝ in atTop, ∀ᶠ i in near y,
    2*R + 2*π ≤ W i ∧ (A i).Valid (W i) q M J ∧ (A' i).Valid (W i) q M J ∧
    F.pair N L i.1 (F.argument N dir i.1 i.2.1 i.2.2) -
      (D.approx δ 1 a t off (R,m,i),G.approx δ a 1 t off (R,m,i)) =
      ((A i).value (W i) R,(A' i).value (W i) R) from ?_)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  have hR' : 1 ≤ R+π := by linarith [pi_pos]
  filter_upwards [fit_chords (B := B) (L := J) hq hc ht packFive_zero hR' zero_lt_one,
    fit_chords (B := B) (L := J) hq hc ht packFive_zero hR' ha] with m one small
  filter_upwards [large.eventually (eventually_ge_atTop (2*R + 2*π)),tilt,data] with i wide ti di
  obtain ⟨c,c',f,g,d,e⟩ := di
  refine ⟨wide,valid ti c.compact c.convex c.first c.last c.bounded c.chord c.transverse,
    valid ti c'.compact c'.convex c'.first c'.last c'.bounded c'.chord c'.transverse,?_⟩
  apply Prod.ext
  · simp only [Prod.fst_sub,CapFrame.pair]
    rw [f.transform c.compact]
    exact SlabChart.row D δ off i d c.compact packFive_preserving zero_lt_one ha wide
      (one ti c).1 (small ti c).2
  · have tr := g.transform c'.compact
    simp only [neg_apply,neg_neg] at tr
    simp only [Prod.snd_sub,CapFrame.pair]
    rw [tr]
    exact SlabChart.row G δ off i e c'.compact packFive_preserving ha zero_lt_one wide
      (small ti c').1 (one ti c').2

theorem PhysicalSweep.control {y : Point}
    (h : PhysicalSweep F N L a t D G δ off y) (ha : 0 < a) (hδ : Tendsto δ atTop (𝓝 0)) :
    MiddleControl (near y) (fun w : Window Input =>
      let i := w.2.2
      F.pair N L i.1 (F.argument N (fun j => t • F.tangent j) i.1 i.2.1 i.2.2) -
        (D.approx δ 1 a t off w,G.approx δ a 1 t off w)) :=
  PhysicalSweepAlong.control h ha hδ

def physicalApproximation {d : ChordSides} {p q r s : ℂ}
    (ha : 0 < a) (hδ : Tendsto δ atTop (𝓝 0)) (ho : Tendsto off atTop (𝓝 ρ))
    (top : SectionLimit d D.upper p) (bottom : SectionLimit d D.lower (conj q))
    (otherTop : SectionLimit d G.upper s) (otherBottom : SectionLimit d G.lower (conj r))
    (charts : ∀ y, PhysicalSweep F N L a t D G δ off y) :
    CapApproximation F N L d a t p q r s :=
  ⟨δ,hδ,D,G,off,ho,top,bottom,otherTop,otherBottom,fun y => (charts y).control ha hδ⟩

end Matheron.Contact.Tangential
