import ExtraZeros
import GridBranches

/-! The Fourier zeros of a nonpolygonal sum account for all its complex
zeros on every real line normalized by the support of the sum. -/
open Set MeasureTheory Filter ConvexBody Matheron.Boundary Matheron.Liu
  Matheron.Mean Matheron.Spectrum
open scoped Real RealInnerProductSpace Topology Pointwise ComplexConjugate
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {T A B : Figure} {a b w : X} {m : ℕ → ℕ}

theorem unit_nonzero (hw : T.innerSupportFun w = 1) : w ≠ 0 := by
  rintro rfl
  simp at hw

theorem unit_opposite (sym : -(T : Set X) = T) (hw : T.innerSupportFun w = 1) :
    T.innerSupportFun (-w) = 1 := by
  have neg : -T = T := SetLike.ext' ((coe_neg T).trans sym)
  rw [← innerSupportFun_neg,neg,hw]

theorem unit_laplace (body : Body (T : Set X)) (sym : -(T : Set X) = T)
    (hw : T.innerSupportFun w = 1) : LaplaceRay (Liu.ray (T : Set X) (axis w)) 1 := by
  have real : bar (axis w) = axis w := by rw [← point_zero,← point_bar,neg_zero]
  obtain ⟨R,bd⟩ := T.isCompact.exists_bound_of_continuousOn
    (f := fun x => x) continuous_id.continuousOn
  have ray := real_ray_laplace body real bd
  refine ⟨ray.toRay,fun z => ?_,ray.nonzero⟩
  have hp := vol_pos body
  rw [Liu.ray,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    inv_mul_le_iff₀ hp,mul_comm (volume.real _)]
  apply norm_setIntegral_le_of_norm_le_const body.compact.measure_lt_top
  intro x hx
  rw [Complex.norm_exp,Real.exp_le_exp,one_mul]
  change (z * (⟪w,x⟫:ℂ)).re ≤ _
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have high := inner_le_innerSupportFun w hx
  have low := inner_le_innerSupportFun (-w) hx
  rw [hw] at high
  rw [unit_opposite sym hw,inner_neg_right] at low
  rw [real_inner_comm w x] at high low
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith,high⟩)

theorem even_line (body : Body (T : Set X)) (sym : -(T : Set X) = T) (w : X) (z : ℂ) :
    exponentialTransform (T : Set X) ((-z) • axis w) =
      exponentialTransform (T : Set X) (z • axis w) := by
  have neg : (-z) • axis w = -(z • axis w) := by ext1 x; simp
  rw [neg]
  have e := neg_laplace body.compact (z • axis w)
  rw [sym] at e
  exact e.symm

theorem on_bands (body : Body (T : Set X)) (sym : -(T : Set X) = T)
    (L : RadialLaw T) (hw : T.innerSupportFun w = 1)
    (bounds : InBands (fun n => L.r n w)) {z : ℂ}
    (root : exponentialTransform (T : Set X) (z • axis w) = 0) :
    ∃ j, z = imaginary (L.r j w) ∨ z = -imaginary (L.r j w) := by
  have nw := unit_nonzero hw
  have real : bar (axis w) = axis w := by rw [← point_zero,← point_bar,neg_zero]
  have ray := unit_laplace body sym hw
  have zero {v : ℂ} (e : exponentialTransform (T : Set X) (v • axis w) = 0) :
      Liu.ray (T : Set X) (axis w) v = 0 := by rw [Liu.ray,e,mul_zero]
  have x := only_imaginary ray (fun v => by rw [Liu.ray,Liu.ray,even_line body sym])
    (fun v => by
      simpa only [real,Complex.conj_conj] using ray_conj (T : Set X) (axis w) (conj v)) bounds
    (fun j => zero ((L.roots w nw _ (bounds.pos j)).mpr ⟨j,rfl⟩)) (zero root)
  have nz : z ≠ 0 := by
    rintro rfl
    exact ray.nonzero 0 (by simpa using zero root)
  have ny : z.im ≠ 0 := fun hy => nz (Complex.ext x hy)
  have pos := div_pos (abs_pos.mpr ny) Real.pi_pos
  have side : z = imaginary (|z.im| / π) ∨ z = -imaginary (|z.im| / π) := by
    unfold imaginary
    rw [mul_div_cancel₀ _ Real.pi_pos.ne']
    rcases lt_or_gt_of_ne ny with h|h
    · right
      apply Complex.ext <;> simp [x,abs_of_neg h]
    left
    apply Complex.ext <;> simp [x,abs_of_pos h]
  have hz : Fibre.laplace (T : Set X) (frequency w (|z.im| / π)) = 0 := by
    rcases side with e|e
    · rw [e] at root
      exact root
    rw [e,even_line body sym] at root
    exact root
  obtain ⟨j,eq⟩ := (L.roots w nw _ pos).mp hz
  exact ⟨j,by rwa [← eq]⟩

theorem BranchData.bands (d : BranchData m A B a b)
    (hw : (A+B).innerSupportFun w = 1) : InBands (fun n => d.law.r n w) := by
  intro n
  simpa only [hw,mul_one,Set.mem_Ioo] using (d.simple n w (unit_nonzero hw)).1

theorem BranchData.offset (d : BranchData m A B a b) (body : Body ((A+B : Figure) : Set X)) (u : X) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ (∀ z, H z ≠ 0) ∧
      ∀ z, exponentialTransform ((A+B : Figure) : Set X) (z • axis u) = d.F u z * d.G u z * H z := by
  apply remove_offset (x := a+b) body _ d.left d.right d.product u
  rw [coe_add,add_add_add_comm,singleton_add_singleton]

end Matheron.DoubleTilt
