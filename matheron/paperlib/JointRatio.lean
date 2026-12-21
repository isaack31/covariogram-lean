import DoubleRatio
import TiltCoordinates
import SectionTracking

/-! The two iterated tilts use a filter along which both marginal
concentrations hold. This identifies the limit without interchanging
two unproved limits. -/
open Set MeasureTheory Filter Matheron.Boundary Matheron.Liu
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "Coords" => ((X × X) × X)
variable {I J : Set (X × X)} {u v : X} {A B : Set X}
    {K : Set E} {φ : E ≃L[ℝ] Coords} {o : E}

private theorem val_complex (K : Set E) (x o : E) :
    (val (recentered (exponentialTransform K) o) x : ℂ) =
      recentered (exponentialTransform K) o (axis x) := by
  rw [val,recentered,real_normalizer]
  change ((↑(laplace K x) * Complex.exp (-(⟪x,o⟫:ℂ))).re:ℂ) = _
  rw [← Complex.ofReal_neg,← Complex.ofReal_exp,← Complex.ofReal_mul,Complex.ofReal_re,
    Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg]
  rfl

private theorem val_ratio (K : Set E) (x y w o : E) :
    (↑(val (recentered (exponentialTransform K) o) (x+y+w) /
      val (recentered (exponentialTransform K) o) (x+y)) : ℂ) =
    exponentialTransform K (axis y + axis w + axis x) * Complex.exp (-(axis w o)) /
      exponentialTransform K (axis y + axis x) := by
  rw [Complex.ofReal_div,val_complex,val_complex,recentered,recentered,map_add,map_add,
    add_comm (axis x),add_right_comm (axis y) (axis x) (axis w)]
  have sum : (axis y + axis w + axis x) o = (axis y + axis x) o + axis w o := by
    rw [add_right_comm]
    rfl
  rw [sum,neg_add,Complex.exp_add,mul_comm (Complex.exp (-((axis y + axis x) o))),← mul_assoc,
    mul_div_mul_right _ _ (Complex.exp_ne_zero _)]

theorem joint_ratio (hK : Body K) (k : IsCompact I) (l : IsCompact J)
    (ci : Convex ℝ I) (cj : Convex ℝ J) (di : Body (base I)) (dj : Body (base J))
    (chart : Chart K I J φ o) (la : Tracks I u A) (lb : Tracks J v B)
    (full : Body (A+B)) (w : X) :
    Tendsto (doubleRatio K (axis (second φ v)) (axis (first φ u)) o (axis (vertical φ w)))
      successive (𝓝 (↑(laplace (A+B) w / laplace (A+B) 0) : ℂ)) := by
  obtain ⟨c,pc,eq⟩ := coordinates hK k l di dj chart
  have sub : successive ≤ (atTop : Filter ℝ) ×ˢ atTop := curry_le_prod
  have lim (y : X) := independent_limit k l ci cj di dj la lb full y
    (tendsto_snd.mono_left sub) (tendsto_fst.mono_left sub)
  have h := (lim w).div (lim 0) (full.laplace_pos _).ne'
  refine ((Complex.continuous_ofReal.tendsto _).comp h).congr (fun z => ?_)
  dsimp only [Function.comp_apply,Pi.div_apply,doubleRatio]
  rw [axis_scale,axis_scale,← map_smul,← map_smul,← val_ratio]
  have zero := eq (z.2 • u) (z.1 • v) 0
  rw [map_zero,add_zero] at zero
  rw [eq,zero,mul_div_mul_left _ _ (mul_pos (mul_pos pc (di.laplace_pos _)) (dj.laplace_pos _)).ne']

end Matheron.DoubleTilt
