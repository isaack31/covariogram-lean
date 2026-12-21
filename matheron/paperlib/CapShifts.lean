import CapSupport
import CrossTransform

/-! Opposite translations preserve the Laplace product. -/

open MeasureTheory Set Filter Metric FormalMultilinearSeries
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Matheron.SignedCaps
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A B C D F : Set E} {u v w x : E} {h : ℝ}

open scoped Pointwise

theorem shifted (a : Body A) (p : E) : Body (A + {p}) :=
  ⟨a.convex.add (convex_singleton _),a.compact.add isCompact_singleton,
    (a.full.add (singleton_nonempty p)).mono subset_interior_add_left⟩

theorem H_add (a : Body A) (p u : E) : H (A + {p}) u = H A u + ⟪u,p⟫ := by
  obtain ⟨x,xa,ex⟩ := attain a u
  obtain ⟨_,⟨y,ya,z,hz,rfl⟩,ey⟩ := attain (shifted a p) u
  have e : z = p := hz
  subst z
  have up := leH a u ya
  have low := leH (shifted a p) u (show x+p ∈ A + {p} from ⟨x,xa,p,rfl,rfl⟩)
  simp only [ey,inner_add_right] at low ⊢
  linarith only [up,low,ex]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem laplace_add (a : Body A) (p u : E) :
    laplace (A + {p}) u = laplace A u * Real.exp ⟪u,p⟫ := by
  rw [laplace,laplace,← integral_indicator (shifted a p).compact.measurableSet,
    ← integral_add_right_eq_self (μ := volume) _ p,← integral_indicator a.compact.measurableSet,
    ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  have hit : x+p ∈ A + {p} ↔ x ∈ A := by
    rw [add_singleton]
    exact (add_left_injective p).mem_set_image
  by_cases hx : x ∈ A
  · rw [indicator_of_mem (hit.mpr hx),indicator_of_mem hx,inner_add_right,Real.exp_add]
  · rw [indicator_of_notMem (mt hit.mp hx),indicator_of_notMem hx,zero_mul]

theorem paired_shift (a : Body A) (b : Body B) (p u : E) :
    laplace (A + {p}) u * laplace (B + {-p}) u = laplace A u * laplace B u := by
  rw [laplace_add a,laplace_add b,inner_neg_right,Real.exp_neg]
  field_simp

end Matheron.SignedCaps
