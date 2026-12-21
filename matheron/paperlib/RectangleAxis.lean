import RectangleZero
import PhysicalScales

/-! For a rectangular sum, scale the zeros on the first coordinate
axis into a fixed countable set, independently of the second width. -/
open Set Filter MeasureTheory Matheron.Contact Matheron.Boundary
open scoped Pointwise Topology
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Coords" => (X ≃L[ℝ] (ℝ × ℝ))
variable {I J : Set (X × X)} {F : Family I} {G : Family J}

open Matheron.Liu Matheron.Mean
open scoped RealInnerProductSpace
namespace Rectangles
variable {e : Coords} {A : Set X} {a b : ℝ}

def direction (e : Coords) :=
  (InnerProductSpace.toDual ℝ X).symm ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp e.toContinuousLinearMap)

theorem inner_direction (e : Coords) (x : X) : ⟪direction e,x⟫ = (e x).1 := by
  rw [direction,InnerProductSpace.toDual_symm_apply]
  rfl

theorem direction_ne (e : Coords) : direction e ≠ 0 := by
  intro eq
  have h := inner_direction e (e.symm (1,0))
  rw [eq,inner_zero_left,e.apply_symm_apply] at h
  exact zero_ne_one h

def periods := {z : ℂ | Complex.exp z - Complex.exp (-z) = 0}

theorem countable_periods : periods.Countable := by
  apply grid_countable (Z := fun z : ℂ => Complex.exp z - Complex.exp (-z)) (by fun_prop)
  refine ⟨1,sub_ne_zero.mpr ?_⟩
  intro h
  have eq := congrArg (fun w : ℂ => ‖w‖) h
  simp only [Complex.norm_exp,Complex.neg_re,Complex.one_re,Real.exp_eq_exp] at eq
  norm_num at eq

theorem InFrame.scale (s : InFrame e A a b) (k : Body A) {x : X} {z : ℂ}
    (zero : Liu.ray (A + {x}) (axis (direction e)) z = 0) :
    z / ((a⁻¹:ℝ):ℂ) ∈ periods := by
  let : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  by_cases nz : z = 0
  · simp [nz,periods]
  have raw : Liu.ray A (axis (direction e)) z = 0 := by
    have hh := ray_scale_zero k one_pos (a := x) (z := z) (u := direction e)
    simpa using hh (by simpa using zero)
  rw [Liu.ray] at raw
  have hit := (mul_eq_zero.mp raw).resolve_left
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr (vol_pos k).ne'))
  have pull : z • axis (direction e) = (probe z).comp e.toContinuousLinearMap := by
    ext1 y
    change z * (⟪direction e,y⟫:ℂ) = z * ((e y).1:ℂ)
    rw [inner_direction]
  obtain ⟨c,nc,ch⟩ := Fibre.linear_laplace e
  rw [pull,ch k.compact,s.image] at hit
  have ev := (moment_zero (s.pos k).1 (s.pos k).2 nz).mp ((mul_eq_zero.mp hit).resolve_left nc)
  rw [Complex.ofReal_neg,mul_neg] at ev
  rw [Complex.ofReal_inv,div_inv_eq_mul]
  exact ev

end Rectangles
end Matheron.DoubleTilt
