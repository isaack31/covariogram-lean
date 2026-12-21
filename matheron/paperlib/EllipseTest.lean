import DiskShell
import DiskExchange
import TransportLines

/-! No boundary probability of a solid ellipse shares a zero
with its area transform on every real direction. -/
open Set MeasureTheory Metric Filter ConvexBody Matheron.Boundary Matheron.Liu
  Matheron.Mean Matheron.Spectrum Matheron.FourRays
open scoped Real RealInnerProductSpace Pointwise Topology
noncomputable section
namespace Matheron.DoubleTilt.Disk
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "D" => Metric.closedBall (0:X) 1

theorem no_lines : ¬ SharedLines D D := by
  intro lines
  obtain ⟨body,sym,bad⟩ := data
  let T : Figure := ⟨D,body.convex,body.compact,body.full.mono interior_subset⟩
  have np : Nonpolygon T := ⟨body,sym,bad⟩
  obtain ⟨L,br⟩ := strict_law np.body np.sym np.infinite
  obtain ⟨μ,prob,n,van⟩ := common_band np L br lines
  obtain ⟨v,hv⟩ := exists_ne (0:X)
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have nu := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  let a := L.r n u
  have r := br n u nu
  have pa : 0 < a := pos_of_mul_pos_left
    (lt_trans (by positivity : 0 < (n:ℝ)+1) r.1.1) (L.pos u nu).le
  have all (w : X) (hw : ‖w‖ = 1) :
      (∫ p : ↥(frontier D), Complex.exp (frequency w a p) ∂μ) = 0 := by
    unfold a
    rw [constant_band (S := T) rfl L br n hu hw]
    exact van w (norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero))
  obtain ⟨int,scale⟩ := exchange (μ := μ) a hu
  exact no_simple_zero (F := fun t => (Fibre.laplace D (frequency u t)).re)
    pa.ne' r.2.1 r.2.2.1 int (abs_nonneg _) (trace_bound all) scale

end Matheron.DoubleTilt.Disk

namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)

/-- A solid affine image of the unit disk, with arbitrary centre. -/
def Ellipse (T : Set X) :=
  ∃ (e : X ≃L[ℝ] X) (v : X), T = shifted (e '' Metric.closedBall (0:X) 1) v

theorem SharedLines.no_ellipse {T : Set X} (lines : SharedLines T T) : ¬ Ellipse T := by
  rintro ⟨e,v,rfl⟩
  exact DoubleTilt.Disk.no_lines (SharedLines.pull e v (isCompact_closedBall _ _) lines)

end Matheron.Boundary
