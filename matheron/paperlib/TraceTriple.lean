import ContactLaw

/-! A boundary covered by two character level sets cannot carry a
probability annihilating the two characters and their product. -/
open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
variable {J : Set (X × Y)} {T : Set Y} {u : X} {s d : Y} {w : Y →L[ℝ] ℂ}

theorem three_modes {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    [IsProbabilityMeasure μ] {x y : Z → ℂ} {a b : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (cover : ∀ z, x z = a ∨ y z = b)
    (ix : Integrable x μ) (iy : Integrable y μ) (ip : Integrable (fun z => x z*y z) μ)
    (hx : (∫ z, x z ∂μ) = 0) (hy : (∫ z, y z ∂μ) = 0) :
    (∫ z, x z*y z ∂μ) ≠ 0 := by
  intro hp
  have h : (∫ z, x z*y z + a*b ∂μ) = ∫ z, b*x z + a*y z ∂μ := by
    apply integral_congr_ae
    filter_upwards with z
    rcases cover z with e|e <;> rw [e] <;> ring
  rw [integral_add ip (integrable_const _),integral_add (ix.const_mul _) (iy.const_mul _),
    integral_const,integral_const_mul,integral_const_mul,hp,hx,hy] at h
  exact mul_ne_zero ha hb (by simpa using h)

theorem no_three_traces (kt : IsCompact T)
    {μ : Measure ↥(frontier T)} (prob : IsProbabilityMeasure μ)
    (law : ∀ w : Y →L[ℝ] ℂ, phaseCancels J u s d w → (∫ z, Complex.exp (w z) ∂μ) = 0)
    {v : Y →L[ℝ] ℂ} {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (cover : ∀ z ∈ frontier T, Complex.exp (w z) = a ∨ Complex.exp (v z) = b)
    (hw : phaseCancels J u s d w) (hv : phaseCancels J u s d v) :
    ¬ phaseCancels J u s d (w+v) := by
  intro hp
  let : CompactSpace ↥(frontier T) :=
    isCompact_iff_compactSpace.mp (kt.of_isClosed_subset isClosed_frontier kt.isClosed.frontier_subset)
  have int {f : ↥(frontier T) → ℂ} (cf : Continuous f) : Integrable f μ :=
    cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have cw : Continuous (fun z : ↥(frontier T) => Complex.exp (w z)) :=
    (w.continuous.comp continuous_subtype_val).cexp
  have cv : Continuous (fun z : ↥(frontier T) => Complex.exp (v z)) :=
    (v.continuous.comp continuous_subtype_val).cexp
  apply three_modes ha hb (fun z : ↥(frontier T) => cover z z.property) (int cw) (int cv) (int (cw.mul cv))
    (law _ hw) (law _ hv)
  simpa only [add_apply,Complex.exp_add] using law _ hp

open Module
local notation "E" => EuclideanSpace ℝ (Fin 6)

/-- For a parallelogram the cover condition holds for the two axial
characters that are one on opposite edges. Only three tests are needed. -/
theorem split_of_three_traces {K P Q : Set E} {p : E →ₗ[ℝ] X}
    {q : E →ₗ[ℝ] ↥(commonPlane P Q)} {C T : Set ↥(commonPlane P Q)}
    (hK : Body K) (sum : K = P+Q)
    (k : IsCompact P) (cv : Convex ℝ P) (dq : finrank ℝ (directions Q) = 4)
    (dim : finrank ℝ (commonPlane P Q) = 2)
    (ker : LinearMap.ker p = directions Q) (ret : ∀ z : commonPlane P Q, q z = z)
    (kc : IsCompact C) (vc : Convex ℝ C) (nc : C.Nonempty)
    (kt : IsCompact T) (ht : 0 < volume.real T) (all : fits (thickChart P p q C) T)
    {s d : commonPlane P Q}
    (plus : tightFace (thickChart P p q C) T u s)
    (minus : tightFace (thickChart P p q C) T (-u) d)
    {w v : ↥(commonPlane P Q) →L[ℝ] ℂ} {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (cover : ∀ z ∈ frontier T, Complex.exp (w z) = a ∨ Complex.exp (v z) = b)
    (hw : phaseCancels (thickChart P p q C) u s d w)
    (hv : phaseCancels (thickChart P p q C) u s d v)
    (hp : phaseCancels (thickChart P p q C) u s d (w+v)) : Splits (K-K) := by
  by_contra no
  obtain ⟨_,prob,law⟩ := thick_phase_law hK sum k cv dq dim ker ret kc vc nc
    kt ht all plus minus no
  exact no_three_traces kt prob law ha hb cover hw hv hp

end Matheron.Boundary
