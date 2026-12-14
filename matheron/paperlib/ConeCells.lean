import TangentExit

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.Caps
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}

/-- The selected plane minimizes the deficit divided by its distance
from the chosen centre. The cell extends outside the body. -/
def cell (hK : Body K) (c : E) (U : Set E) (u : E) :=
  {x : E | ∀ v ∈ U, depth hK u x / depth hK u c ≤ depth hK v x / depth hK v c}

/-- The minimizing planes stay the same everywhere on an open ray. -/
theorem cell_ray (hK : Body K) {c : E} {U : Set E} {u : E} (hu : u ∈ U)
    (pos : ∀ v ∈ U, 0 < depth hK v c) {a : ℝ} (ha : 0 < a) (x : E) :
    (1-a) • c + a • x ∈ cell hK c U u ↔ x ∈ cell hK c U u := by
  have eq (v) (hv : v ∈ U) :
      depth hK v ((1-a) • c + a • x) / depth hK v c =
        (1-a) + a * (depth hK v x / depth hK v c) := by
    rw [depth_affine _ _ _ _ _ _ (sub_add_cancel _ _), add_div,
      mul_div_cancel_right₀ _ (pos v hv).ne',mul_div_assoc]
  simp only [cell,mem_ofPred_eq,eq u hu]
  exact forall_congr' fun v => forall_congr' fun hv => by
    rw [eq v hv,add_le_add_iff_left,mul_le_mul_iff_right₀ ha]

/-- At height t along the oblique axis b, the cross-section cut out by
the cell inequalities has all support offsets multiplied by the same scalar. -/
theorem cell_section (hK : Body K) {c p b : E} {U : Set E} {u : E}
    (hu : u ∈ U) (pos : ∀ v ∈ U, 0 < depth hK v c) (hp : depth hK u p = 0)
    (ray : depth hK u c • b = p - c) (y : E) (tangent : ⟪u,y⟫ = 0)
    (t : ℝ) :
    p + y - t • b ∈ cell hK c U u ↔
      ∀ v ∈ U, ⟪v,y⟫ ≤ (1-t/depth hK u c) * depth hK v p := by
  have H := pos u hu
  have db (v : E) : depth hK u c * ⟪v,b⟫ = depth hK v c - depth hK v p := by
    rw [← real_inner_smul_right,ray,inner_sub_right]
    simp only [depth]
    ring
  have dot : ⟪u,b⟫ = 1 := by
    apply mul_left_cancel₀ H.ne'
    rw [db,hp,sub_zero,mul_one]
  have e (v) : depth hK v (p + y - t • b) = depth hK v p - ⟪v,y⟫ + t * ⟪v,b⟫ := by
    rw [depth,inner_sub_right,inner_add_right,real_inner_smul_right,depth]; ring
  have un : depth hK u (p + y - t • b) = t := by rw [e,hp,tangent,dot];ring
  simp only [cell,mem_ofPred_eq,un]
  refine forall_congr' fun v => forall_congr' fun hv => ?_
  rw [le_div_iff₀ (pos v hv),e,sub_mul,one_mul,div_mul_eq_mul_div,div_mul_eq_mul_div,
    le_sub_iff_add_le]
  have g : t * depth hK v c / depth hK u c =
      t * depth hK v p / depth hK u c + t * ⟪v,b⟫ := by
    field_simp
    linear_combination -t * db v
  rw [g]
  constructor <;> intro k <;> linarith

/-- Transverse frequencies must annihilate the oblique axis to keep
the exponential factor independent of the depth parameter. -/
theorem oblique_frequency {u b : E} (ub : ⟪u,b⟫ = 1) (a : E) :
    let ξ := a - ⟪a,b⟫ • u
    ⟪ξ,b⟫ = 0 ∧ (∀ y : E, ⟪u,y⟫ = 0 → ⟪ξ,y⟫ = ⟪a,y⟫) ∧
      ‖ξ‖ ≤ (1 + ‖b‖ * ‖u‖) * ‖a‖ := by
  refine ⟨by simp [inner_sub_left,real_inner_smul_left,ub],fun y h => ?_,?_⟩
  · simp [inner_sub_left,real_inner_smul_left,h]
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    have h := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm a b) (norm_nonneg u)
    linarith

end Matheron.Caps
