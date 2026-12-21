import VerticalRay
import AxisTransport

/-! Localize the two axial and two diagonal frequencies by comparing
six area integrals with zero. No choice of frame or zero is assumed. -/
open Set MeasureTheory Real Module Matheron.FourRays
open scoped Pointwise
noncomputable section
namespace Matheron.Boundary
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {T : Set E} {μ : E ≃L[ℝ] (ℝ × ℝ)} {β γ θ h : ℝ}

/-- The profile scale is attained, which lets us control the phase
of every comparison by the strips of the John frame. -/
private def Supported (T : Set E) (μ : E ≃L[ℝ] (ℝ × ℝ)) (θ h : ℝ) : Prop :=
  IsGreatest ((fun p => cos θ*(μ p).1 + sin θ*(μ p).2) '' T) h ∧
    HasProfile (areaRay T μ (rayDir θ)) h

private theorem horizontal_lower (f : JohnFrame T μ β γ) (data : Supported T μ 0 h) :
    π < firstZero T μ (rayDir 0) := by
  obtain ⟨p,hp,e⟩ := data.1.1
  simp only [cos_zero,sin_zero,one_mul,zero_mul,add_zero] at e
  have one : h ≤ 1 := e ▸ (abs_le.mp (f.strips p hp).1).2
  have r := data.2.first.1.1.1
  have pos := data.2.1
  have nonneg : 0 ≤ firstRadius (areaRay T μ (rayDir 0)) :=
    nonneg_of_mul_nonneg_left (pi_pos.trans r).le pos
  exact r.trans_le ((mul_le_mul_of_nonneg_left one nonneg).trans_eq (mul_one _))

private theorem vertical_lower (body : Body T) (sym : -T = T) (f : JohnFrame T μ β γ)
    (data : Supported T μ (π/2) h) :
    2.84 < firstZero T μ (rayDir (π/2)) := by
  obtain ⟨p,hp,e⟩ := data.1.1
  simp only [cos_pi_div_two,sin_pi_div_two,one_mul,zero_mul,zero_add] at e
  have cap : h ≤ 1.155 := e ▸ (abs_le.mp (frame_height f sym hp)).2
  have pos := vertical_sign body sym f
  apply lt_of_le_of_ne ((data.2.bracket (t := 2.84) (by norm_num)).1
    (by linarith only [cap,pi_gt_d2]) pos.le)
  intro eq
  rw [eq,data.2.first.2,Complex.zero_re] at pos
  exact lt_irrefl _ pos

/-- Neither axial lower bound needs any Fourier sign hypothesis. -/
theorem axial_lower_bounds (body : Body T) (sym : -T = T) (bad : ¬ FourHull T)
    (f : JohnFrame T μ β γ) :
    π < firstZero T μ (rayDir 0) ∧ 2.84 < firstZero T μ (rayDir (π/2)) := by
  obtain ⟨_,_,data⟩ := supported_profiles body sym bad μ
  exact ⟨horizontal_lower f (data 0),vertical_lower body sym f (data (π/2))⟩

/-- At the upper diagonal endpoint the integral need only be estimated
if the entire projected phase is below 2π. -/
def DiagonalTests (T : Set E) (μ : E ≃L[ℝ] (ℝ × ℝ)) (θ : ℝ) : Prop :=
  0 < (areaRay T μ (rayDir θ) (2.29/(√2/2))).re ∧
  ((∀ p ∈ T, (3.32/(√2/2))*(cos θ*(μ p).1+sin θ*(μ p).2) < 2*π) →
    (areaRay T μ (rayDir θ) (3.32/(√2/2))).re ≤ 0)

private theorem diagonal (sym : -T = T) (f : JohnFrame T μ β γ) (data : Supported T μ θ h)
    (angle : θ = π/4 ∨ θ = -(π/4))
    (test : DiagonalTests T μ θ) :
    Frequency 229 332 (firstZero T μ (rayDir θ)*(√2/2)) := by
  obtain ⟨p,hp,e⟩ := data.1.1
  have c : 0 < √2/2 := by positivity
  have cap : h ≤ (√2/2)*2.155 := by
    have x := (abs_le.mp (f.strips p hp).1).2
    have y := abs_le.mp (frame_height f sym hp)
    rw [← e]
    rcases angle with rfl|rfl <;> simp only [cos_neg,sin_neg,cos_pi_div_four,sin_pi_div_four]
    · rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith only [x,y.2]) c.le
    · rw [neg_mul,← sub_eq_add_neg,← mul_sub]
      exact mul_le_mul_of_nonneg_left (by linarith only [x,y.1]) c.le
  have ph : 2.29/(√2/2)*h < 2*π := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ c]
    calc
      _ ≤ 2.29*((√2/2)*2.155) := by gcongr
      _ < _ := by linarith only [c,mul_lt_mul_of_pos_right pi_gt_d2 c]
  have lo := (div_le_iff₀ c).mp ((data.2.bracket (by positivity)).1 ph test.1.le)
  have hi := (le_div_iff₀ c).mp ((data.2.bracket (t := 3.32/(√2/2)) (by positivity)).2
    (fun hlt => test.2 fun p hp => lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (data.1.2 (show cos θ*(μ p).1+sin θ*(μ p).2 ∈ _ from ⟨p,hp,rfl⟩)) (by positivity)) hlt))
  unfold Frequency firstZero
  norm_num
  constructor <;> linarith only [lo,hi]

structure SignBounds (T : Set E) (μ : E ≃L[ℝ] (ℝ × ℝ)) : Prop where
  x : (areaRay T μ (rayDir 0) 4.15).re ≤ 0
  y : (areaRay T μ (rayDir (π/2)) 3.87).re ≤ 0
  plus : DiagonalTests T μ (π/4)
  minus : DiagonalTests T μ (-(π/4))

theorem SignBounds.directions (tests : SignBounds T μ) (body : Body T) (sym : -T = T)
    (bad : ¬ FourHull T) (f : JohnFrame T μ β γ) :
    FourDirections T μ (firstZero T μ ∘ rayDir) β γ := by
  obtain ⟨h,_,profiles⟩ := supported_profiles body sym bad μ
  have data (t) : Supported T μ t (h t) := profiles t
  obtain ⟨lo,lv⟩ := axial_lower_bounds body sym bad f
  have a : Frequency 314 415 (firstZero T μ (rayDir 0)) := by
    have hi := ((data 0).2.bracket (t := 4.15) (by norm_num)).2 (fun _ => tests.x)
    unfold Frequency
    norm_num
    unfold firstZero at lo ⊢
    constructor <;> linarith only [lo,hi,pi_gt_d2]
  have b : Frequency 284 387 (firstZero T μ (rayDir (π/2))) := by
    have hi := ((data (π/2)).2.bracket (t := 3.87) (by norm_num)).2 (fun _ => tests.y)
    unfold Frequency
    norm_num
    unfold firstZero at lv ⊢
    constructor <;> linarith only [lv,hi]
  exact ⟨f.ordered,f.boundary body,a,b,diagonal sym f (data _) (Or.inl rfl) tests.plus,
    diagonal sym f (data _) (Or.inr rfl) tests.minus⟩

end Matheron.Boundary
