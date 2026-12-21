import AxisStrip
import FibreRows
import ZeroSector
import RowSupport

/-! The row obtained by tilting a positive-volume fibre has no
real horizontal zeros after a common complex dilation in a sector.
The degree need only be attained at the origin. -/
open Set MeasureTheory Filter Polynomial Matheron.Contact Matheron.Liu
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Boundary
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
local notation "X₄" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (E ≃L[ℝ] (X₂ × X₄))
variable {K : Set E} {e : Frame} {x : X₂} {P : ℂ → ℂ[X]} {i j : V}
    {f g : V → ℂ} {p q v : E} {d l : ℕ}

private theorem fibre_sector (hK : Body K) (pos : 0 < fibreVolume (e '' K) x)
    {z : ℂ} (hz : radialSector z) (u : E) :
    fibreRatio K e x (z • Liu.axis u) ≠ 0 := by
  let L := Complex.reCLM.comp (verticalPart e (Liu.axis u))
  let a := (InnerProductSpace.toDual ℝ X₄).symm L
  have eq : verticalPart e (Liu.axis u) = Liu.axis a := by
    ext1 y
    change _ = (⟪(InnerProductSpace.toDual ℝ X₄).symm L,y⟫:ℂ)
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  unfold fibreRatio
  refine div_ne_zero ?_ (Complex.ofReal_ne_zero.mpr pos.ne')
  rw [weight_sep]
  refine mul_ne_zero (Complex.exp_ne_zero _) ?_
  intro bad
  change exponentialTransform (sec4 (e '' K) x) (z • verticalPart e (Liu.axis u)) = 0 at bad
  have le := zero_sector (fibre_body e hK pos) a z 0 (by simp) (by rwa [zero_add,← eq])
  rw [finrank_euclideanSpace_fin] at le
  unfold radialSector at hz
  linarith [abs_nonneg z.im]

private theorem avoid_row (row : TiltRow K f g p q i j d l (Liu.axis v) (fibreRatio K e x) P)
    (hK : Body K) (pos : 0 < fibreVolume (e '' K) x) (real : ∃ w, i = Liu.axis w)
    (z : ℂ) (hz : radialSector z) (r : ℝ) : (P z).eval ((r:ℂ)*z) ≠ 0 := by
  obtain ⟨w,rfl⟩ := real
  intro zero
  have h := row.product ((r:ℂ)*z) z
  dsimp only at h
  rw [zero,mul_zero,mul_comm (r:ℂ),← smul_smul,axis_scale] at h
  rw [← smul_add z (Liu.axis (r • w)) (Liu.axis v),← map_add] at h
  exact (mul_ne_zero (fibre_sector hK pos hz _) (Complex.exp_ne_zero _)) h

/-- Only the leading coefficient at zero is required to be nonzero.
A finite-degree loss on the ray is enough, even for an entire row
whose degree drops at other complex arguments. -/
theorem fibre_power (row : TiltRow K f g p q i j d l (Liu.axis v) (fibreRatio K e x) P)
    (hK : Body K) (pos : 0 < fibreVolume (e '' K) x) (real : ∃ w, i = Liu.axis w)
    (nz : (P 0).coeff d ≠ 0) :
    ∃ B > (0:ℝ), ∃ n : ℕ, ∀ᶠ t : ℝ in atTop,
      ‖(P t).eval 0‖ ≤ B * t^n * ‖(P t).coeff d‖ := by
  obtain ⟨n,h⟩ := relative_power_on_sector (a := fun j z => (P z).coeff j)
    (d := d) row.analytic (fun z hz r => by
      rw [← eval_eq_sum_range' (Nat.lt_succ_of_le (row.degree z))]
      exact avoid_row row hK pos real z hz r)
  have near : ∀ᶠ x : ℝ in 𝓝[>] 0, (P x).coeff d ≠ 0 :=
    ((show Continuous (fun x : ℝ => (P x).coeff d) from
      (row.analytic d).continuous.comp Complex.continuous_ofReal).continuousAt.eventually_ne
      (x := (0:ℝ)) (y := 0) (by simpa using nz)).filter_mono nhdsWithin_le_nhds
  obtain ⟨x,nx,px⟩ := (near.and self_mem_nhdsWithin).exists
  have hx : 0 < x := px
  have ax : 0 < ‖(P x).coeff d‖ := norm_pos_iff.mpr nx
  have cx : 0 < ‖(P x).coeff 0‖ := by
    rw [coeff_zero_eq_eval_zero]
    apply norm_pos_iff.mpr
    simpa using avoid_row row hK pos real x (by simpa [radialSector,abs_of_pos hx] using hx) 0
  refine ⟨‖(P x).coeff 0‖ / (x^n * ‖(P x).coeff d‖),by positivity,n,?_⟩
  filter_upwards [eventually_ge_atTop x] with t ht
  have bd := h x hx.ne' (t/x) ((one_le_div hx).mpr ht)
  rw [← Complex.ofReal_mul,mul_div_cancel₀ _ hx.ne',div_pow] at bd
  rw [← coeff_zero_eq_eval_zero]
  field_simp at bd ⊢
  linarith only [bd]

theorem fibre_subexp (row : TiltRow K f g p q i j d l (Liu.axis v) (fibreRatio K e x) P)
    (hK : Body K) (pos : 0 < fibreVolume (e '' K) x) (real : ∃ w, i = Liu.axis w)
    (nz : (P 0).coeff d ≠ 0) {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ‖(P t).eval 0‖ ≤ Real.exp (ε*t) * ‖(P t).coeff d‖ := by
  obtain ⟨B,_,n,h⟩ := fibre_power row hK pos real nz
  have small := (isLittleO_pow_exp_pos_mul_atTop n pe).const_mul_left B
  filter_upwards [small.bound zero_lt_one,h] with t ht bd
  refine bd.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (norm_nonneg _))
  simpa only [one_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using ht

end Matheron.Boundary
