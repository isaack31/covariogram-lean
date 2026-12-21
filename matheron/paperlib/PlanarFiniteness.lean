import DiagonalUpper
import SignBounds

/-! Proposition 60. The contour is defined by the least positive zero
of the area transform. Each boundary probability vanishes in only
finitely many directions, in arbitrary linear coordinates. -/
open Set MeasureTheory Real Module Matheron.FourRays
open scoped Pointwise
noncomputable section
namespace Matheron.Boundary
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {T : Set E} {μ : E ≃L[ℝ] (ℝ × ℝ)} {β γ θ : ℝ}

theorem diagonal_signs (body : Body T) (sym : -T = T) (f : JohnFrame T μ β γ)
    (angle : θ = π/4 ∨ θ = -(π/4)) : DiagonalTests T μ θ := by
  obtain ⟨e,_,_,_,_,axis,strip⟩ := diagonal_chart f angle
  refine ⟨?_,diagonal_upper body sym e axis strip⟩
  have pos := strip.positive (body.compact.image e.continuous) (image_neg sym e)
  obtain ⟨a,pa,eq⟩ := area_chart body e axis
  rw [eq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_pos pa pos

/-- All six comparisons hold. Both diagonals use the stronger lower
endpoint 2.29 even for an orthogonal pair of contacts. -/
theorem frame_signs (body : Body T) (sym : -T = T) (f : JohnFrame T μ β γ) :
    SignBounds T μ := by
  obtain ⟨a,b⟩ := axial_signs body sym f
  exact ⟨a,b,diagonal_signs body sym f (Or.inl rfl),diagonal_signs body sym f (Or.inr rfl)⟩

theorem first_curve_directions (body : Body T) (sym : -T = T) (bad : ¬ FourHull T)
    (dim : finrank ℝ E = 2) : ∃ μ β γ, FourDirections T μ (firstZero T μ ∘ rayDir) β γ := by
  obtain ⟨μ,β,γ,f⟩ := john_frame body sym dim
  exact ⟨μ,β,γ,(frame_signs body sym f).directions body sym bad f⟩

theorem first_curve_finite (body : Body T) (sym : -T = T) (bad : ¬ FourHull T)
    (ν : E ≃L[ℝ] (ℝ × ℝ)) (σ : Measure ↥(frontier T)) [IsProbabilityMeasure σ] :
    {v : ℝ × ℝ | v.1^2+v.2^2 = 1 ∧
      (∫ p : ↥(frontier T), wave ν (firstZero T ν) v p ∂σ) = 0}.Finite := by
  have dim : finrank ℝ E = 2 := by rw [ν.toLinearEquiv.finrank_eq]; simp
  obtain ⟨_,_,_,test⟩ := first_curve_directions body sym bad dim
  exact finite_in_any_chart body sym bad test ν σ

theorem first_curve_uncovered (body : Body T) (sym : -T = T) (bad : ¬ FourHull T)
    (ν : E ≃L[ℝ] (ℝ × ℝ)) {ι : Type} [Countable ι] (σ : ι → Measure ↥(frontier T))
    (prob : ∀ i, IsProbabilityMeasure (σ i)) :
    ∃ v : ℝ × ℝ, v.1^2+v.2^2 = 1 ∧
      ∀ i, (∫ p : ↥(frontier T), wave ν (firstZero T ν) v p ∂σ i) ≠ 0 := by
  let Z (i : ι) := {v : ℝ × ℝ | v.1^2+v.2^2 = 1 ∧
    (∫ p : ↥(frontier T), wave ν (firstZero T ν) v p ∂σ i) = 0}
  have few (i) : (Z i).Countable := by
    have := prob i
    exact (first_curve_finite body sym bad ν (σ i)).countable
  have un : ¬ (Icc (0:ℝ) 1).Countable := by
    intro h
    have zero := h.measure_zero (volume : Measure ℝ)
    norm_num [volume_Icc] at zero
  by_contra! h
  apply un
  apply ((countable_iUnion few).image Prod.fst).mono
  intro x hx
  have unit : x^2+(√(1-x^2))^2 = 1 := by
    rw [sq_sqrt (by nlinarith only [hx.1,hx.2])]
    ring
  obtain ⟨i,hi⟩ := h (x,√(1-x^2)) unit
  exact ⟨(x,√(1-x^2)),mem_iUnion.mpr ⟨i,unit,hi⟩,rfl⟩

end Matheron.Boundary
