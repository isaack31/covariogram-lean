import PolePotential

/-! The two comparisons may use four different times. This file derives the
integrated estimate for a level from the geometric bounds at that level. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Matheron.Contact

local notation "Pole" => ℂ ⊕ Unit

def Sample.atPole (x : Sample) (ν : ℕ → Measure Pole) (a : ℕ → ℝ)
    (ε : ℝ) (z : ℂ) : Prop :=
  ∀ k, x.P k = a k + ∫ w, poleKernel z (ε * Real.exp (-x.time)) w ∂(ν k)

theorem KernelPair.symm {W : Type*} [MeasurableSpace W] {x y : Sample}
    {ν : ℕ → Measure W} {d : ℝ} {F : W → ℝ≥0∞}
    (h : KernelPair x y ν d F) : KernelPair y x ν d F := by
  obtain ⟨f,g,rep,major⟩ := h
  refine ⟨g,f,fun n => ?_,fun w => ?_⟩
  · obtain ⟨fi,gi,b,hx,hy⟩ := rep n
    exact ⟨gi,fi,b,hy,hx⟩
  · rw [abs_sub_comm]
    exact major w

/-- A common exceptional set contains every near pole for these two samples.
The centre v and radius R may be chosen separately for each comparison. -/
def WindowPair (ν : ℕ → Measure Pole) (a : ℕ → ℝ) (ε : ℝ)
    (E : Set (ℂ × Pole)) (A B : ℝ≥0∞) (z : ℂ) (d : ℝ) (x y : Sample) : Prop :=
  ∃ (v : ℂ) (R : ℝ), 0 < R ∧ x.atPole ν a ε z ∧ y.atPole ν a ε v ∧
    ε * Real.exp (-x.time) ≤ R ∧ ε * Real.exp (-y.time) ≤ R ∧ dist z v ≤ R ∧
    (∀ w : ℂ, dist z w < 2 * R → (z,Sum.inl w) ∈ E) ∧
    ENNReal.ofReal ((|x.time - y.time| + Real.log (1 + dist z v /
      min (ε * Real.exp (-x.time)) (ε * Real.exp (-y.time)))) / d) ≤ A ∧
    ENNReal.ofReal (dist z v / R / d) ≤ B

variable {ν : ℕ → Measure Pole} {a : ℕ → ℝ} {ε : ℝ}
  {E : Set (ℂ × Pole)} {A B : ℝ≥0∞}

theorem WindowPair.bound {z : ℂ} {d : ℝ} {x y : Sample}
    (h : WindowPair ν a ε E A B z d x y)
    (mass : ∀ k, ν k univ = (k : ℝ≥0∞)) (he : 0 < ε) (hd : 0 < d)
    {F : Pole → ℝ≥0∞} (inside : ∀ w, (z,w) ∈ E → A ≤ F w)
    (floorBound : ∀ w, B ≤ F w) : KernelPair x y ν d F := by
  obtain ⟨v,R,hR,hx,hy,rx,ry,close,near,lo,hi⟩ := h
  refine ⟨poleKernel z (ε * Real.exp (-x.time)),poleKernel v (ε * Real.exp (-y.time)),
    fun k => ?_,?_⟩
  · have : IsFiniteMeasure (ν k) := ⟨by rw [mass]; exact ENNReal.natCast_lt_top k⟩
    exact ⟨integrable_poleKernel _ _ (mul_pos he (Real.exp_pos _)),
      integrable_poleKernel _ _ (mul_pos he (Real.exp_pos _)), a k, hx k, hy k⟩
  rintro (w | w)
  · have cancel (t u q : ℝ) : t - q - (u - q) = t - u := by ring
    simp only [poleKernel,Sum.elim_inl,cancel]
    rcases lt_or_ge (dist z w) (2 * R) with h | h
    · exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (kernel_move_exp z v w he x.time y.time) hd.le)).trans (lo.trans (inside _ (near w h)))
    · exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
        (kernel_far z v w hR rx ry close h) hd.le)).trans (hi.trans (floorBound _))
  · change ENNReal.ofReal (|(0:ℝ) - 0| / d) ≤ _
    simp

/-- The per-level conclusion needed in ComparisonControl. Only E needs
to be measurable. No regularity of G or of a choice of v is required. -/
theorem controlled_level {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {G : ℂ → Set Comparison} {m : ℝ≥0∞} {C ρ : ℝ} {j : ℕ}
    (mass : ∀ k, ν k univ = (k : ℝ≥0∞)) (he : 0 < ε)
    (hE : MeasurableSet E) (small : ∀ w, μ {x | (x,w) ∈ E} ≤ m)
    (le : B ≤ A) (budget : A * m + B ≤ envelope C ρ j)
    (pairs : ∀ z, ∀ i ∈ G z, i.level = j →
      WindowPair ν a ε E A B z i.gap i.first i.left ∧
      WindowPair ν a ε E A B z i.gap i.last i.right) :
    ∃ F : ℂ → Pole → ℝ≥0∞, Measurable (Function.uncurry F) ∧
      (∀ z, ∀ i ∈ G z, i.level = j →
        KernelPair i.first i.left ν i.gap (F z) ∧ KernelPair i.right i.last ν i.gap (F z)) ∧
      ∀ w, (∫⁻ z, F z w ∂μ) ≤ envelope C ρ j := by
  classical
  let F (z : ℂ) (w : Pole) := if (z,w) ∈ E then A else B
  refine ⟨F,?_,?_,?_⟩
  · change Measurable (E.piecewise (fun _ => A) (fun _ => B))
    exact Measurable.piecewise hE measurable_const measurable_const
  · intro z i hi hj
    have inside (w) (h : (z,w) ∈ E) : A ≤ F z w := by simp [F,h]
    have outer (w) : B ≤ F z w := by unfold F; split <;> first | exact le | exact le_rfl
    obtain ⟨x,y⟩ := pairs z i hi hj
    exact ⟨x.bound mass he i.pos inside outer,(y.bound mass he i.pos inside outer).symm⟩
  · intro w
    refine (per_pole_cost (G := fun x => F x w) (near := A) (far := B)
      (small w) ?_ ?_).trans ?_
    · intro z hz
      change (z,w) ∈ E at hz
      simp [F,hz]
    · intro z hz
      change (z,w) ∉ E at hz
      simp [F,hz]
    · simpa only [measure_univ,mul_one] using budget

end Matheron.Contact
