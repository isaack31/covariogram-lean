import BoxTransforms

/-! Compact convex families of full rectangles over a disk. One side
length is affine in the first base coordinate. -/
open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Matheron.DoubleTilt.Boxes
local notation "X" => EuclideanSpace ℝ (Fin 2)

def width (x : X) : ℝ := 2 + x 0

def sectionBox (row : Bool) (x : X) :=
  if row then rect (width x) 1 else rect 1 (width x)

def panel (row : Bool) := {p : X × X | ‖p.1‖ ≤ 1 ∧ p.2 ∈ sectionBox row p.1}

theorem widths {x : X} (h : ‖x‖ ≤ 1) : 0 < width x ∧ width x ≤ 3 := by
  have ha := (PiLp.norm_apply_le x 0).trans h
  rw [Real.norm_eq_abs,abs_le] at ha
  unfold width
  constructor <;> linarith

theorem section_body (row : Bool) {x : X} (h : ‖x‖ ≤ 1) : Body (sectionBox row x) := by
  cases row
  · exact rect_body zero_lt_one (widths h).1
  · exact rect_body (widths h).1 zero_lt_one

theorem width_eq {row : Bool} {x y : X} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (e : sectionBox row x = sectionBox row y) : x 0 = y 0 := by
  have eq : width x = width y := by
    cases row
    · exact (sides zero_lt_one (widths hx).1 zero_lt_one (widths hy).1 e).2
    · exact (sides (widths hx).1 zero_lt_one (widths hy).1 zero_lt_one e).1
  exact add_left_cancel eq

theorem panel_base (row : Bool) : Prod.fst '' panel row = {x : X | ‖x‖ ≤ 1} := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact hp.1
  · intro hx
    obtain ⟨z,hz⟩ := (section_body row hx).full.mono interior_subset
    exact ⟨(x,z),⟨hx,hz⟩,rfl⟩

private theorem panel_mem (row : Bool) (z : X × X) :
    z ∈ panel row ↔ ‖z.1‖ ≤ 1 ∧ |z.2 (if row then 0 else 1)| ≤ width z.1 ∧
      |z.2 (if row then 1 else 0)| ≤ 1 := by
  cases row <;> simp [panel,sectionBox,mem_rect,and_comm]

theorem panel_compact (row : Bool) : IsCompact (panel row) := by
  have closed : IsClosed (panel row) := by
    rw [show panel row = {z : X × X | ‖z.1‖ ≤ 1 ∧
      |z.2 (if row then 0 else 1)| ≤ width z.1 ∧ |z.2 (if row then 1 else 0)| ≤ 1}
      from Set.ext (panel_mem row)]
    have c (j : Fin 2) : Continuous (fun z : X × X => |z.2 j|) := by fun_prop
    have d : Continuous (fun z : X × X => width z.1) := by unfold width; fun_prop
    exact (isClosed_le continuous_fst.norm continuous_const).inter
      ((isClosed_le (c _) d).inter (isClosed_le (c _) continuous_const))
  apply ((isCompact_closedBall (0:X) 1).prod (rect_body
    (by norm_num : (0:ℝ) < 3) (by norm_num : (0:ℝ) < 3)).compact).of_isClosed_subset closed
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  refine ⟨by simpa [Metric.mem_closedBall] using hx,mem_rect.mpr ?_⟩
  have le := (widths hx).2
  cases row <;> simp [sectionBox,mem_rect] at hy <;>
    constructor <;> linarith

theorem panel_convex (row : Bool) : Convex ℝ (panel row) := by
  intro p hp q hq a b ha hb eq
  have bound (u v r s : ℝ) (hu : |u| ≤ r) (hv : |v| ≤ s) :
      |a*u+b*v| ≤ a*r+b*s := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    exact add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
  rw [panel_mem] at hp hq ⊢
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,PiLp.add_apply,
    PiLp.smul_apply,smul_eq_mul,width] at hp hq ⊢
  refine ⟨(norm_add_le _ _).trans ?_,(bound _ _ _ _ hp.2.1 hq.2.1).trans ?_,
    (bound _ _ _ _ hp.2.2 hq.2.2).trans ?_⟩
  · rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
    nlinarith [hp.1,hq.1]
  · linarith
  · linarith

theorem expose_unit {x u : X} {r : ℝ} (hx : ‖x‖ = 1) (hr : 0 < r) (eq : u = r • x)
    (y : X) (hy : ‖y‖ ≤ 1) :
    ⟪u,y⟫ ≤ ⟪u,x⟫ ∧ (⟪u,x⟫ ≤ ⟪u,y⟫ → y = x) := by
  rw [eq,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hx,one_pow]
  have sub := norm_sub_sq_real x y
  rw [hx] at sub
  have ly := pow_le_one₀ (norm_nonneg y) hy (n := 2)
  constructor
  · exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖x-y‖]) hr.le
  · intro le
    have up := le_of_mul_le_mul_left le hr
    apply Eq.symm
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x-y‖]))

end Matheron.DoubleTilt.Boxes
