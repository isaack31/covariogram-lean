import ThickChart
import AutomaticZero
import RationalEnds

/-! A boundary probability for actual thickened sections of a
six-dimensional Minkowski sum, under paired tight contacts. -/
open Set MeasureTheory Filter Module
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E" => EuclideanSpace ℝ (Fin 6)
variable {K P Q : Set E} {p : E →ₗ[ℝ] X}
variable {q : E →ₗ[ℝ] ↥(commonPlane P Q)} {C T : Set ↥(commonPlane P Q)}

/-- At one frequency, a strict degree drop and equal limits of the
other two factors suffice. The formulas need only hold eventually. -/
theorem phaseCancels.of_rational {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {J : Set (X × Y)} {u : X} {s d : Y} {w : Y →L[ℝ] ℂ}
    {A B : Polynomial ℂ} {f g : ℝ → ℂ} {b : ℂ} (deg : A.degree < B.degree)
    (lf : Tendsto f atTop (𝓝 b)) (lg : Tendsto g atTop (𝓝 b))
    (plus : ∀ᶠ t : ℝ in atTop, phaseMean J u s w t = A.eval (t:ℂ) / B.eval (t:ℂ) * f t)
    (minus : ∀ᶠ t : ℝ in atTop, phaseMean J (-u) d w t = A.eval (-(t:ℂ)) / B.eval (-(t:ℂ)) * g t) :
    phaseCancels J u s d w :=
  cancel_ends deg lf lg plus minus

/-- A common boundary law for every frequency satisfying first-order
cancellation. The area lower bound is derived from nonsplitting. -/
theorem thick_phase_law (hK : Body K) (sum : K = P+Q)
    (k : IsCompact P) (v : Convex ℝ P) (dq : finrank ℝ (directions Q) = 4)
    (dim : finrank ℝ (commonPlane P Q) = 2)
    (ker : LinearMap.ker p = directions Q) (ret : ∀ z : commonPlane P Q, q z = z)
    (kc : IsCompact C) (vc : Convex ℝ C) (nc : C.Nonempty)
    (kt : IsCompact T) (ht : 0 < volume.real T) (all : fits (thickChart P p q C) T)
    {u : X} {s d : commonPlane P Q}
    (plus : tightFace (thickChart P p q C) T u s)
    (minus : tightFace (thickChart P p q C) T (-u) d)
    (no : ¬ Splits (K-K)) :
    ∃ μ : Measure ↥(frontier T), IsProbabilityMeasure μ ∧ ∀ w : ↥(commonPlane P Q) →L[ℝ] ℂ,
      phaseCancels (thickChart P p q C) u s d w →
        (∫ z, Complex.exp (w z) ∂μ) = 0 := by
  have base : Body (Prod.fst '' (thickChart P p q C)) := by
    rw [thick_base nc]
    exact projected_body hK sum k v dq ker
  have mass := thick_detectable hK sum k v dq dim ker ret kc vc nc ht all no
  exact phase_law base (thick_compact k kc) kt (nonempty_of_measureReal_ne_zero ht.ne')
    all plus minus (mass u) (mass (-u))

end Matheron.Boundary
