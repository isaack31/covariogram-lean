import SquareGrid

/-! A single boundary measure must work for all directions that
separate two points of the first section. -/
open Set MeasureTheory Filter
noncomputable section
namespace Matheron.Boundary
local notation "Pair" => ℝ × ℝ
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] {T C : Set Y}

def SharedLines (C T : Set Y) : Prop :=
  ∃ μ : Measure ↥(frontier T), IsProbabilityMeasure μ ∧
    ∀ ξ : Y →L[ℝ] ℝ, (∃ p ∈ C, ∃ q ∈ C, ξ p ≠ ξ q) →
      ∃ z : ℂ, (∫ y in T, Complex.exp (z * ξ y)) = 0 ∧
        (∫ y : ↥(frontier T), Complex.exp (z * ξ y) ∂μ) = 0

theorem square_hits {μ : Measure ↥(frontier T)} (kt : IsCompact T) (e : Y ≃L[ℝ] Pair) (c : Pair)
    (shape : (fun y => e y - c) '' T = unitSquare)
    (zero : ∀ ξ : Y →L[ℝ] ℝ, (∃ p ∈ C, ∃ q ∈ C, ξ p ≠ ξ q) →
      ∃ z : ℂ, (∫ y in T, Complex.exp (z * ξ y)) = 0 ∧
        (∫ y : ↥(frontier T), Complex.exp (z * ξ y) ∂μ) = 0)
    (a b : ℝ) (sep : ∃ p ∈ C, ∃ q ∈ C, a*(e p).1+b*(e p).2 ≠ a*(e q).1+b*(e q).2) :
    ∃ z : ℂ, (∫ p : ↥(frontier T), Complex.exp (z*a*(e p - c).1 + z*b*(e p - c).2) ∂μ) = 0 ∧
      (z*a ∈ periods ∨ z*b ∈ periods) := by
  let ξ := (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    e.toContinuousLinearMap
  obtain ⟨z,area,bound⟩ := zero ξ sep
  have eq (p : Y) : z * (ξ p : ℂ) = z*a*(e p).1 + z*b*(e p).2 := by
    change z * ((a*(e p).1 + b*(e p).2 : ℝ) : ℂ) = _
    rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul]
    ring
  refine ⟨z,?_,parallelogram_period kt e c shape ?_⟩
  · let u := -(z*a*c.1 + z*b*c.2)
    have shift (p : ↥(frontier T)) :
        Complex.exp (z*a*(e p - c).1 + z*b*(e p - c).2) =
          Complex.exp u * Complex.exp (z * ξ p) := by
      rw [← Complex.exp_add,eq]
      congr 1
      simp only [Prod.fst_sub,Prod.snd_sub,Complex.ofReal_sub,u]
      ring
    simp_rw [shift]
    rw [integral_const_mul,bound,mul_zero]
  · simpa only [eq] using area

/-- Translated unit-square coordinates. No choice of a zero as a
continuous function of the line is needed. -/
theorem SharedLines.not_parallelogram (h : SharedLines C T) (kt : IsCompact T)
    (e : Y ≃L[ℝ] Pair) (c : Pair) (shape : (fun y => e y - c) '' T = unitSquare)
    (wide : ∃ p ∈ C, ∃ q ∈ C, (e p).1 ≠ (e q).1)
    (high : ∃ p ∈ C, ∃ q ∈ C, (e p).2 ≠ (e q).2) : False := by
  obtain ⟨μ,prob,zero⟩ := h
  let : CompactSpace ↥(frontier T) :=
    isCompact_iff_compactSpace.mp (kt.of_isClosed_subset isClosed_frontier kt.isClosed.frontier_subset)
  let x (p : ↥(frontier T)) := ((e p - c).1 : ℂ)
  let y (p : ↥(frontier T)) := ((e p - c).2 : ℂ)
  have cx : Continuous x := by unfold x; fun_prop
  have cy : Continuous y := by unfold y; fun_prop
  let F (a b : ℂ) := ∫ p, Complex.exp (a*x p + b*y p) ∂μ
  have hits (a b : ℝ)
      (sep : ∃ p ∈ C, ∃ q ∈ C, a*(e p).1+b*(e p).2 ≠ a*(e q).1+b*(e q).2) :
      ∃ z : ℂ, F (z*a) (z*b) = 0 ∧ (z*a ∈ periods ∨ z*b ∈ periods) :=
    square_hits kt e c shape zero a b sep
  have noper : (0:ℂ) ∉ periods := fun h => h.1 rfl
  have hor : ∃ a ∈ periods, F a 0 = 0 := by
    obtain ⟨a,hz,hp⟩ := hits 1 0 (by simpa using wide)
    simp only [Complex.ofReal_zero,Complex.ofReal_one,mul_one,mul_zero] at hz hp
    exact ⟨a,hp.resolve_right noper,hz⟩
  have ver : ∃ b ∈ periods, F 0 b = 0 := by
    obtain ⟨b,hz,hp⟩ := hits 0 1 (by simpa using high)
    simp only [Complex.ofReal_zero,Complex.ofReal_one,mul_one,mul_zero] at hz hp
    exact ⟨b,hp.resolve_left noper,hz⟩
  have count := countable_grid_slopes (μ := μ) cx cy (square_edge kt e c shape) F (fun _ _ => rfl) hor ver
  obtain ⟨p,hp,q,hq,dx⟩ := wide
  let bad := {r : ℝ | (e p).1 + r*(e p).2 = (e q).1 + r*(e q).2}
  have tiny : bad.Subsingleton := by
    intro r hr s hs
    change (e p).1 + r*(e p).2 = (e q).1 + r*(e q).2 at hr
    change (e p).1 + s*(e p).2 = (e q).1 + s*(e q).2 at hs
    have h : (r-s)*((e p).2-(e q).2) = 0 := by linear_combination hr - hs
    rcases mul_eq_zero.mp h with e₁|e₂
    · exact sub_eq_zero.mp e₁
    rw [sub_eq_zero.mp e₂] at hr
    exact (dx (add_right_cancel hr)).elim
  apply not_countable_univ (α := ℝ)
  apply (tiny.countable.union count).mono
  intro r _
  by_cases same : r ∈ bad
  · exact Or.inl same
  obtain ⟨z,hz,hg⟩ := hits 1 r ⟨p,hp,q,hq,by rw [one_mul,one_mul]; exact same⟩
  simp only [Complex.ofReal_one,mul_one] at hz hg
  refine Or.inr ⟨z,?_,hz,hg⟩
  rintro rfl
  rw [zero_mul] at hg
  exact noper (hg.elim id id)

end Matheron.Boundary
