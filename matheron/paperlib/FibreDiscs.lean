import DoubleTilt
import FibreSupport
import RowInterpolation

/-! Any polynomial factor of the section transform with constant
degree has subexponential relative growth on both real rays. -/
open Set MeasureTheory Filter Polynomial Matheron.Contact Matheron.Liu
open scoped RealInnerProductSpace
noncomputable section
namespace Matheron.Boundary
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
local notation "X₄" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (E ≃L[ℝ] (X₂ × X₄))
variable {K : Set E} {x : X₂} {P : ℂ → ℂ[X]} {i : V} {w : E}

private theorem dual_coordinate (e : Frame) (j : V) (real : ∀ y, (j y).im = 0) :
    ∃ a : X₄, ∀ y : X₄, j (e.symm (0,y)) = (⟪a,y⟫:ℂ) := by
  let h := Complex.reCLM.comp (verticalPart e j)
  refine ⟨(InnerProductSpace.toDual ℝ X₄).symm h, fun y => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  change j (e.symm (0,y)) = ((j (e.symm (0,y))).re:ℂ)
  exact Complex.ext rfl (real _)

theorem fibre_clear (e : Frame) (hK : Body K) (pos : 0 < fibreVolume (e '' K) x)
    (real : ∀ y, (i y).im = 0)
    (divide : ∀ s z : ℂ, (P z).eval s = 0 →
      fibreIntegral (e '' K) (fibreWeight e (s • i + z • Liu.axis w)) x = 0) :
    clearDiscs P := by
  obtain ⟨u,eu⟩ := dual_coordinate e i real
  obtain ⟨v,ev⟩ := dual_coordinate e (Liu.axis w) (fun _ => rfl)
  intro R pr
  filter_upwards [double_tilt_ne (fibre_body e hK pos) u v pr] with t good z hz s hs zero
  have bad := divide s z zero
  rw [weight_sep] at bad
  apply good z hz s hs
  have eq := (mul_eq_zero.mp bad).resolve_left (Complex.exp_ne_zero _)
  refine Eq.trans ?_ eq
  apply integral_congr_ae
  filter_upwards with y
  change _ = Complex.exp ((s:ℂ) * i (e.symm (0,y)) + z * Liu.axis w (e.symm (0,y)))
  rw [eu,ev]

theorem no_fibre_excess (e : Frame) (hK : Body K) (pos : 0 < fibreVolume (e '' K) x)
    (real : ∀ y, (i y).im = 0)
    (divide : ∀ s z : ℂ, (P z).eval s = 0 →
      fibreIntegral (e '' K) (fibreWeight e (s • i + z • Liu.axis w)) x = 0)
    {d : ℕ} (deg : ∀ z, (P z).natDegree = d) (live : ∀ z, P z ≠ 0)
    (coef : ∀ j, Differentiable ℂ (fun z => (P z).coeff j))
    {ε : ℝ} (pe : 0 < ε) : ¬ rowExcess P ε := by
  intro h
  refine h.not_clear pe deg live coef ⟨fibre_clear e hK pos real divide,
    fibre_clear (w := -w) e hK pos real ?_⟩
  intro s z zero
  have shift : z • Liu.axis (-w) = (-z) • Liu.axis w := by
    rw [map_neg]
    ext1 y
    change z * (-(Liu.axis w y)) = (-z) * Liu.axis w y
    rw [mul_neg,neg_mul]
  rw [shift]
  exact divide s (-z) zero

end Matheron.Boundary
