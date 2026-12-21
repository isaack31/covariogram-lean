import ArcCoordinates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Tactic.LinearCombination

/-! Two notions of radius on the unit circle. Use the same chord
constants for the angle and for the ambient metric. -/
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "E" => EuclideanSpace ℝ (Fin 2)

open InnerProductGeometry

theorem frame_of_normal (n : E) (hn : ‖n‖ = 1) :
    ∃ e : OrthonormalBasis (Fin 2) ℝ E, e 1 = n := by
  let s : Set (Fin 2) := {1}
  let v : Fin 2 → E := fun _ => n
  have h : Orthonormal ℝ (s.domRestrict v) := by
    refine ⟨fun _ => hn,?_⟩
    intro i j hij
    have hi : i.val = 1 := i.property
    have hj : j.val = 1 := j.property
    exact (hij (Subtype.ext (hi.trans hj.symm))).elim
  obtain ⟨e,he⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (v := v) (s := s) (by simp) h
  exact ⟨e,he 1 rfl⟩

/-- On the unit circle a cap has tangent half-width between r and 2r. -/
def CapWindow (n : E) (r : ℝ) (U : Set E) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ 0 < b ∧ a^2+b^2 = 1 ∧ r ≤ a/b ∧ a/b ≤ 2*r ∧
    ∀ v : E, ‖v‖ = 1 → (v ∈ U ↔ b < ⟪n,v⟫)

theorem slope_of_cut {x y a b : ℝ} (unit : x^2+y^2 = 1)
    (pa : 0 ≤ a) (pb : 0 < b) (ab : a^2+b^2 = 1) :
    b < y ↔ |x| < a/b*y := by
  have eq : (a*y)^2 - (|x| * b)^2 = y^2-b^2 := by
    rw [mul_pow,mul_pow,sq_abs]
    linear_combination y^2 * ab - b^2 * unit
  rw [div_mul_eq_mul_div,lt_div_iff₀ pb]
  have p := mul_nonneg (abs_nonneg x) pb.le
  constructor
  · intro h
    have py := pb.trans h
    apply (sq_lt_sq₀ p (mul_nonneg pa py.le)).mp
    linarith only [eq,(sq_lt_sq₀ pb.le py.le).mpr h]
  · intro h
    have py := pos_of_mul_pos_right (p.trans_lt h) pa
    apply (sq_lt_sq₀ pb.le py.le).mp
    linarith only [eq,(sq_lt_sq₀ p (mul_nonneg pa py.le)).mpr h]

variable {r : ℝ} {n : E}

theorem angle_window (hn : ‖n‖ = 1) (pr : 0 < r) (small : r ≤ 1/4) :
    CapWindow n r {v | angle n v < r} := by
  have pi : r ≤ Real.pi := by linarith [Real.two_le_pi]
  have hc : 1/2 ≤ Real.cos r := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := r)]
  have pc : 0 < Real.cos r := by linarith
  refine ⟨Real.sin r,Real.cos r,Real.sin_nonneg_of_nonneg_of_le_pi pr.le pi,
    pc,Real.sin_sq_add_cos_sq r,?_,?_,?_⟩
  · rw [← Real.tan_eq_sin_div_cos]
    exact Real.le_tan pr.le (by linarith [Real.two_le_pi])
  · rw [div_le_iff₀ pc]
    nlinarith [Real.sin_le pr.le,mul_le_mul_of_nonneg_left hc pr.le]
  · intro v hv
    have eq : Real.cos (angle n v) = ⟪n,v⟫ := by rw [cos_angle,hn,hv,one_mul,div_one]
    change angle n v < r ↔ _
    rw [← eq]
    refine ⟨Real.cos_lt_cos_of_nonneg_of_le_pi (angle_nonneg n v) pi,fun h => ?_⟩
    exact lt_of_not_ge fun bad => h.not_ge (Real.strictAntiOn_cos.antitoneOn
      ⟨pr.le,pi⟩ ⟨angle_nonneg n v,angle_le_pi n v⟩ bad)

theorem ball_window (hn : ‖n‖ = 1) (pr : 0 < r) (small : r ≤ 1/4) :
    CapWindow n r (ball n r) := by
  let b := 1-r^2/2
  let a := Real.sqrt (1-b^2)
  have hc : 1/2 ≤ b := by unfold b; nlinarith
  have pb : 0 < b := by linarith
  have cu : b ≤ 1 := by unfold b; nlinarith
  have pa : 0 ≤ a := Real.sqrt_nonneg _
  have ss : a^2 = 1-b^2 := Real.sq_sqrt (by nlinarith)
  have eq : a^2 = r^2*(1-r^2/4) := by rw [ss]; unfold b; ring
  refine ⟨a,b,pa,pb,by linarith,?_,?_,?_⟩
  · rw [le_div_iff₀ pb]
    have h : b^2 ≤ 1-r^2/4 := by
      have h' : b ≤ 1-r^2/4 := by unfold b; nlinarith
      nlinarith
    apply (sq_le_sq₀ (mul_nonneg pr.le pb.le) pa).mp
    rw [mul_pow,eq]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg r)
  · rw [div_le_iff₀ pb]
    have sr : a ≤ r := by nlinarith [sq_nonneg (r^2)]
    nlinarith
  · intro v hv
    rw [mem_ball,dist_comm,dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) pr.le,
      norm_sub_sq_real,hn,hv]
    unfold b
    constructor <;> intro h <;> linarith

end Matheron.Contact
