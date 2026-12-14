import HorizontalParity
import MomentAxes

open Set Module MeasureTheory
open scoped Pointwise
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {P Q : Set E₆} {p q z : E₆ →ₗ[ℝ] Base} {C F D E : Set Base}
    {r s : Base → ℝ} {a : Triple}

/-- The fixed template is already translated to its symmetry centre. -/
structure Template (C : Set Base) : Prop where
  compact : IsCompact C
  convex : Convex ℝ C
  full : (interior C).Nonempty
  sym : -C = C

/-- Only the scale is prescribed. The translation is free at each point. -/
def Sections (P : Set E₆) (p z : E₆ →ₗ[ℝ] Base) (C : Set Base) (r : Base → ℝ) : Prop :=
  ∀ x ∈ p '' P, 0 ≤ r x ∧ ∃ d : Base, planeSection P p z x = {d} + r x • C

def AreaLaw (C F : Set Base) (a : Triple) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
    Square.diag (x • C + y • F) 0 =
      a.1 * (x : ℂ)^2 + a.2.1 * x * y + a.2.2 * (y : ℂ)^2

theorem area_law (c : Template C) (d : Template F) : ∃ a, Regular a ∧ AreaLaw C F a := by
  obtain ⟨b,hb,h⟩ := normalize_shape c.compact c.convex c.full c.sym
  obtain ⟨e,he,j⟩ := normalize_shape d.compact d.convex d.full d.sym
  obtain ⟨k,edges,law⟩ := Lift.kernel h j
  obtain ⟨x,y,z,_⟩ := edges.2 2 (by decide) (by decide)
  change k 1 1 ≠ 0 at z
  have nb : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have ne : (e:ℂ) ≠ 0 := by exact_mod_cast he.ne'
  refine ⟨(k 2 0 * (b:ℂ)^2,k 1 1 * b * e,k 0 2 * (e:ℂ)^2),
    ⟨by simp [x,nb],by simp [z,nb,ne],by simp [y,ne]⟩,?_⟩
  intro u v hu hv
  have l := law 0 (b*u) (e*v) (mul_nonneg hb.le hu) (mul_nonneg he.le hv)
  rw [smul_smul,smul_smul,show b*u*b⁻¹ = u by field_simp,show e*v*e⁻¹ = v by field_simp,
    Moments.mix_two edges.1 (by simp) (by simp) |>.2] at l
  have j₀ : Square.diag (u • C + v • F) 0 = ∫ _ in u • C + v • F, (1 : ℂ) := by
    simp [Square.diag,Z]
  simp only [heightPower,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,
    Complex.ofReal_mul,pow_one] at l
  rw [j₀,l]
  ring

theorem Sections.neg (h : Sections P p z C r) (c : Template C) :
    Sections (-P) p z C (fun x => r (-x)) := by
  intro x hx
  rw [image_neg] at hx
  obtain ⟨a,d,e⟩ := h (-x) hx
  refine ⟨a,-d,?_⟩
  rw [planeSection_neg,e,neg_add,← smul_set_neg,c.sym,neg_singleton]

theorem area_shift (d : Base) (C : Set Base) :
    Square.diag ({d} + C) 0 = Square.diag C 0 := by
  let : (volume : Measure Base).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  simp [Square.diag,Z,singleton_add,Measure.real_def]

end Matheron.Fibre.Modes.Horizontal
