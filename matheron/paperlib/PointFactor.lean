import FactorRows
import PointRows

/-! Exclude singleton sections using the real joint transform and
a single nonvanishing leading coefficient of the tilted factor. -/
open Set MeasureTheory Filter Polynomial
open scoped RealInnerProductSpace Pointwise Topology
noncomputable section
namespace Matheron.Boundary
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
variable {I J : Set (X₂ × Y)} {y : X₂} {v u : X₂}

open Matheron.Liu
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
variable {K : Set E} {i j : V} {f g Z : V → ℂ} {p q : E} {n m : ℕ} {Q : ℂ → ℂ[X]}

theorem no_point_factor (k : IsCompact I) (l : IsCompact J)
    (ci : Convex ℝ I) (cj : Convex ℝ J) (dim : Module.finrank ℝ Y = 2)
    (bi : Body (Prod.fst '' I)) (bj : Body (Prod.fst '' J))
    {x₀ : X₂} (hx₀ : x₀ ∈ Prod.fst '' I) (full : (interior (sliceAt I x₀)).Nonempty)
    (hy : y ∈ Prod.fst '' J) (fy : (interior (sliceAt J y)).Nonempty)
    {o : Y} (point : ∀ x ∈ Prod.fst '' I, ⟪u,x⟫ = bi.support 0 u → sliceAt I x ⊆ {o})
    {Cpos Cneg : ℝ}
    (plus : ∀ᶠ t : ℝ in atTop, t^2 * areaMean J v t ≤ Cpos)
    (minus : ∀ᶠ t : ℝ in atTop, t^2 * areaMean J (-v) t ≤ Cneg)
    (hK : Body K) (prodK : ∀ z, exponentialTransform K z = f z * g z)
    (ri : ∃ x, i = axis x) (rj : ∃ y, j = axis y) (sf : ShiftBound f) (sg : ShiftBound g)
    (af : Along (recentered f p) i n) (ag : Along (recentered g q) j m)
    (other : TiltRow K g f q p j i m n 0 Z Q) (nz : (Q 0).coeff m ≠ 0)
    {d e : ℝ → ℝ} (pd : ∀ s, 0 < d s) (pe : ∀ t, 0 < e t)
    (joint : ∀ s t : ℝ, exponentialTransform K ((s:ℂ) • j + (t:ℂ) • i) =
      ↑(d s * e t * jointArea I J u v s t)) : False := by
  obtain ⟨R,S,P,deg,degP,pos,pv,row,col⟩ :=
    reversed_rows hK prodK ri rj sf sg af ag other nz pd pe joint
      (jointArea_limit k l ci cj dim bi bj hy fy plus u) (areaMean_pos k ci dim bi hx₀ full u)
  exact no_point_rows k l ci cj dim bi bj hx₀ full hy fy point plus minus
    R S P deg degP pos pv row col

end Matheron.Boundary
