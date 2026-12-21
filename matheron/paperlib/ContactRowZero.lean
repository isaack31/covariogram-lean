import RodCharts
import DualRows

/-! A vanishing extended coefficient gives an actual polynomial row
on the thickened plot. The frame used for the physical row need only
share its axis with the tracked frame. Uniqueness of the tilted limit
identifies the two normalized section transforms. -/
open Set Filter MeasureTheory Matheron.Contact Matheron.Liu Matheron.Boundary
  Matheron.Boundary.Endpoint Matheron.Mean
open scoped Topology Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.DoubleTilt
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "W" => (X₂ →L[ℝ] ℂ)
local notation "Coords" => ((X₂ × X₂) × X₂)
variable {φ : E ≃L[ℝ] Coords} {K L P Q : Set E} {p q : E}
    {f g : V → ℂ} {a b : BaseContact K} {d l : ℕ} {k : ℕ → ℕ}
    {I J : Set (X₂ × X₂)} {F : Family I} {G : Family J}

theorem row_zero_of_dual (hK : Body K) (ag : AnalyticOnNhd ℂ g univ)
    (chart : Chart K I J φ (p+q)) (i : F.idx) (j : G.idx) {c : BaseContact K}
    (mc : ∀ z, (c.frame z).1 = rowMap φ z) (loc : c.x - rowMap φ (p+q) = F.point i)
    (same : a.axis = c.axis) (col : b.axis = Liu.axis (second φ (normal j)))
    {C : ℕ → W → ℂ} (an : ∀ m, AnalyticOnNhd ℂ (C m) univ)
    (row : ∀ (s : ℂ) (w : W), let v := s • b.axis + pull φ w
      recentered (fibreRatio K a.frame a.x) (p+q) v =
        reversedJet (recentered g q) a.axis l 0 v *
          ∑ m ∈ Finset.range (d+1), C m w * s^m)
    (live : C d 0 ≠ 0) {w : W} (hit : C d w = 0) :
    RowZero (verticalSum J (F.sets i)) (normal j) w := by
  obtain ⟨e,r,image,link⟩ := section_chart chart i mc loc
  have horizontal (y : Y) : b.axis (c.frame.symm (0,y)) = (⟪normal j,(e y).1⟫:ℂ) := by
    rw [col,link]
    change (⟪second φ (normal j),c.frame.symm (0,y)⟫:ℂ) = _
    rw [second,ContinuousLinearMap.adjoint_inner_left]
    rfl
  have vertical (y : Y) : pull φ w (c.frame.symm (0,y)) = w (e y).2 := by
    rw [link]
    rfl
  have identity (v : V) : fibreRatio K a.frame a.x v = fibreRatio K c.frame c.x v := by
    have limit := a.contact_limit hK v
    rw [same] at limit
    exact tendsto_nhds_unique limit (c.contact_limit hK v)
  obtain ⟨R,deg,coef,top,eval⟩ := polynomial_slice an d w
  have product (s z : ℂ) :
      let v := s • b.axis + z • pull φ w
      recentered (fibreRatio K c.frame c.x) (p+q) v =
        reversedJet (recentered g q) a.axis l 0 v * (R z).eval s := by
    have eq := row s (z • w)
    dsimp only [recentered] at eq ⊢
    rw [map_smul,identity] at eq
    rw [eval]
    exact eq
  obtain ⟨B,hB,law⟩ := fibre_phase_row (p := p) (q := q) (j := a.axis) (l := l)
    (P := R) c.frame c.x hK e r image horizontal vertical c.pos ag product
  refine ⟨d,R,B,deg,coef,⟨0,?_⟩,hB,law,?_⟩
  · rw [top,show (0:ℂ) • w = 0 from zero_smul ℂ w]
    exact live
  rw [top,one_smul,hit]

end Matheron.DoubleTilt
