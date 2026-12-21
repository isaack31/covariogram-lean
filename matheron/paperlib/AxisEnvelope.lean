import CurveSplit

/-! A bound for the transform on an entire real axis, including
the half-line where no volume limit has been assumed. -/
open Set MeasureTheory Module Filter Polynomial Matheron.Liu
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
local notation "X₄" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
variable {K L P Q : Set E} {W : Submodule ℝ E} {σ : E →ₗ[ℝ] W}
    {a b : BaseContact K} {f g Z : V → ℂ} {p q x y : E} {n l : ℕ}
    {R S : ℂ → ℂ[X]}

open Matheron.Contact

theorem BaseContact.axis_upper (hK : Body K) (b : BaseContact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖exponentialTransform K ((t:ℂ) • b.axis)‖ ≤
        C * laplace (Prod.fst '' (b.frame '' K)) (t • b.dir) := by
  obtain ⟨c,hc,F⟩ := transform_fubini b.frame hK
  have wt : Continuous (fibreWeight b.frame (0:V)) :=
    ((0:V).continuous.comp b.frame.symm.continuous).cexp
  obtain ⟨_,B,bd⟩ := fibreIntegral_bounds (hK.compact.image b.frame.continuous) wt
  refine ⟨‖c‖ * (|B| + 1),mul_pos (norm_pos_iff.mpr hc) (by positivity),fun t => ?_⟩
  have f := F 0 b.dir t
  rw [zero_add] at f
  rw [BaseContact.axis,f,norm_mul,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have iw : IntegrableOn (fun x : X₂ => Real.exp ⟪t • b.dir,x⟫)
      (Prod.fst '' (b.frame '' K)) :=
    (Real.continuous_exp.comp (innerSL ℝ (t • b.dir)).continuous).continuousOn.integrableOn_compact
      b.body.compact
  rw [laplace,← integral_const_mul]
  refine norm_integral_le_of_norm_le (iw.const_mul (|B|+1)) ?_
  filter_upwards [ae_restrict_mem b.body.compact.measurableSet] with x hx
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,mul_comm]
  exact mul_le_mul_of_nonneg_right ((bd x hx).trans ((le_abs_self B).trans
    (le_add_of_nonneg_right zero_le_one))) (Real.exp_pos _).le

theorem BaseContact.normalizer (b : BaseContact K) {D : Set X₂} {s : X₂}
    (shift : D = (fun y => y-s) '' (Prod.fst '' (b.frame '' K))) (t : ℝ) :
    (laplace D (t • b.dir) : ℂ)⁻¹ * Complex.exp (-((t:ℂ)*(⟪b.dir,s⟫:ℂ))) =
      (laplace (Prod.fst '' (b.frame '' K)) (t • b.dir) : ℂ)⁻¹ := by
  have real (D : Set X₂) (v : X₂) : Fibre.laplace D (Liu.axis v) = (laplace D v : ℂ) := by
    unfold Fibre.laplace laplace
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall fun y => (Complex.ofReal_exp ⟪v,y⟫).symm)
  have tr : (laplace D (t • b.dir) : ℂ) = Complex.exp (-((t:ℂ)*(⟪b.dir,s⟫:ℂ))) *
      (laplace (Prod.fst '' (b.frame '' K)) (t • b.dir) : ℂ) := by
    rw [shift,← real,← real,← Complex.ofReal_mul,← real_inner_smul_left]
    exact Fibre.translate_laplace b.body.compact (Liu.axis (t • b.dir)) s
  rw [tr,mul_inv_rev,mul_assoc,inv_mul_cancel₀ (Complex.exp_ne_zero _),mul_one]

theorem BaseContact.transfer_negative (hK : Body K) (b : BaseContact K)
    {A : ℝ → ℝ} {c : ℂ} {M : ℝ}
    (scale : ∀ t : ℝ, (A t : ℂ) = c * (Z ((t:ℂ) • b.axis) /
      (laplace (Prod.fst '' (b.frame '' K)) (t • b.dir) : ℂ)))
    (bd : ∀ᶠ t : ℝ in atTop, ‖(t:ℂ)^2 * (Z ((↑(-t):ℂ) • b.axis) /
      exponentialTransform K ((↑(-t):ℂ) • b.axis))‖ ≤ M) :
    ∃ B, ∀ᶠ t : ℝ in atTop, t^2 * A (-t) ≤ B := by
  obtain ⟨C,pC,up⟩ := b.axis_upper hK
  refine ⟨‖c‖ * (|M| * C),?_⟩
  filter_upwards [bd] with t ht
  let v := (↑(-t):ℂ) • b.axis
  let m := laplace (Prod.fst '' (b.frame '' K)) ((-t) • b.dir)
  have pm : 0 < m := b.body.laplace_pos _
  have nz : exponentialTransform K v ≠ 0 := by
    obtain ⟨x,hx⟩ := baseAxis_real b.frame b.dir
    unfold v BaseContact.axis
    rw [hx,axis_scale,real_normalizer]
    exact Complex.ofReal_ne_zero.mpr (hK.laplace_pos _).ne'
  have id : (↑(t^2 * A (-t)):ℂ) =
      c * ((t:ℂ)^2 * (Z v / exponentialTransform K v) *
        (exponentialTransform K v / (m:ℂ))) := by
    rw [Complex.ofReal_mul,Complex.ofReal_pow,scale]
    change (t:ℂ)^2 * (c * (Z v / (m:ℂ))) = _
    field_simp
  have est : ‖exponentialTransform K v / (m:ℂ)‖ ≤ C := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg pm.le]
    exact (div_le_iff₀ pm).mpr (up _)
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs,← Complex.norm_real,id,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (ht.trans (le_abs_self _)) est
    (norm_nonneg _) (abs_nonneg _)) (norm_nonneg _)

end Matheron.Boundary
