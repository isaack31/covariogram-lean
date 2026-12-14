import ThreeModes

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Matheron.Fibre.Modes

local notation "Plane" => ℝ × ℝ
local notation "Form" => Plane →L[ℝ] ℂ
local notation "W" => (Plane × Plane) × Plane
local notation "E₆" => EuclideanSpace ℝ (Fin 6)

/-- The two vertical coordinates are tested at the same frequency. -/
def diagonal (f g : Form) (z : ℂ) : W →L[ℝ] ℂ :=
  (f.coprod g).coprod ((z • Complex.ofRealCLM).coprod (z • Complex.ofRealCLM))

/-- The four transform formulas, before imposing equal covariograms.
Diagonal coefficients have been absorbed into V and V'. -/
def Formulas (P Q : Set W) (A B : Set (Plane × ℝ)) (z : ℂ) : Prop :=
  ∃ U U' V V' : Form → Triple, Full U ∧ Full V ∧
    Continuous (fun x => minors (U x) (U' x)) ∧ Continuous (fun y => minors (V y) (V' y)) ∧
    Roofs A z U U' ∧ Roofs B z V V' ∧
    ∀ f g, let v := diagonal f g z
           z^2 * laplace P v = pair (U f) (V g) ∧
           z^2 * laplace P (-v) = pair (U' f) (V' g) ∧
           z^2 * laplace Q v = pair (U f) (V' g) ∧
           z^2 * laplace Q (-v) = pair (U' f) (V g)

private theorem expand {P Q : Set W} {A B : Set (Plane × ℝ)} {z : ℂ}
    (h : Formulas P Q A B z) (eq : ∀ v, Fibre.pair P v = Fibre.pair Q v) :
    Expansion A B z := by
  obtain ⟨U,U',V,V',u,v,p,q,r,s,m⟩ := h
  refine ⟨U,U',V,V',u,v,p,q,r,s,?_⟩
  intro f g
  obtain ⟨a,b,c,d⟩ := m f g
  have e := eq (diagonal f g z)
  unfold Fibre.pair at e
  rw [← a,← b,← c,← d,mul_mul_mul_comm,e,mul_mul_mul_comm]

/-- A conditional test on actual six-dimensional bodies, with one
common linear chart and independent translations. No identity between
the products of the four transforms is assumed. -/
theorem prism_of_covariogram {K L : Set E₆} {A B : Set (Plane × ℝ)}
    (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (a : Source A) (b : Source B) (e : E₆ ≃ₗ[ℝ] W) (s t : W) {z : ℂ} (nz : z ≠ 0)
    (h : ∀ᶠ u in 𝓝 z, Formulas ((fun x => e x - s) '' K) ((fun x => e x - t) '' L) A B u) :
    Prism A ∨ Prism B := by
  let : (volume : Measure Plane).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : (volume : Measure (Plane × Plane)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : (volume : Measure W).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  apply prism_alternative a b nz
  filter_upwards [h] with u hu
  exact expand hu ((affine_iff hK hL e s t).mp eq)

end Matheron.Fibre.Modes
