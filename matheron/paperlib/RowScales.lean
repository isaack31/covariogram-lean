import PhysicalContacts
import GridDivisors

/-! A positive width on the fixed side forces infinitely many zeros.
The physical coefficient is an entire quotient and need not be a
normalized ray. Translations and positive dilations are kept explicit. -/
open ConvexBody MeasureTheory Matheron.Spectrum
open Set Filter Matheron.Boundary Matheron.Liu Matheron.Contact Matheron.Mean
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E₆ →L[ℝ] ℂ)
local notation "Coords" => ((X × X) × X)

theorem RayFamily.infinite_zeros {m : ℕ → ℕ} {T : Figure} {a : X} {F : X → ℂ → ℂ}
    (ray : RayFamily m ((T : Set X) + {a}) F) (hk : StrictMono m)
    (sym : -(T : Set X) = T) {w : X} (pos : 0 < T.innerSupportFun w) :
    {z | F w z = 0}.Infinite := by
  classical
  intro fin
  let H := T.innerSupportFun w
  have grow : OppositeGrowth (F w) := by
    refine ⟨H,pos,?_⟩
    intro small
    obtain ⟨R,bound⟩ := fin.isBounded.exists_norm_le
    obtain ⟨N,late⟩ := eventually_atTop.mp (small.and (eventually_gt_atTop R))
    apply (show H < 2 * T.innerSupportFun w by unfold H; linarith).not_ge
    refine le_of_tendsto (ray.opposite sym w) ?_
    filter_upwards [(Scales.grid_escapes.comp hk) N] with n hn
    let s := Scales.grid (m n)
    change s.avg _ ≤ H
    rw [← s.const H]
    apply s.mono
    intro i hi
    obtain ⟨low,large⟩ := late _ (hn i hi)
    have pt := s.pos i
    have nz (z : ℂ) (e : ‖z‖ = s.t i) : F w z ≠ 0 :=
      fun hit => large.not_ge (e ▸ bound z hit)
    have p := nz (s.t i) (by rw [Complex.norm_real,Real.norm_of_nonneg pt.le])
    have q := nz (-(s.t i : ℂ)) (by rw [norm_neg,Complex.norm_real,Real.norm_of_nonneg pt.le])
    rw [div_le_iff₀ pt,oppositeLog,
      ← Real.log_mul (norm_ne_zero_iff.mpr p) (norm_ne_zero_iff.mpr q),← norm_mul]
    exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr (mul_ne_zero p q))).mpr (not_le.mp low).le
  obtain ⟨_,c,hc⟩ := (ray.order w).hadamard (ray.entire w) (ray.origin w)
  let S := fin.toFinset
  have off (z : ℂ) (hz : z ∉ S) : mult (F w) z = 0 :=
    mult_off (ray.entire w) (fun hit => hz (fin.mem_toFinset.mpr hit))
  apply grow.not_exp_polynomial (c + ∑ z ∈ S, (mult (F w) z : ℂ) * z⁻¹)
    (Polynomial.C (F w 0) * ∏ z ∈ S,
      (1 - Polynomial.C z⁻¹ * Polynomial.X) ^ mult (F w) z)
  intro t
  rw [hc,finite_canonical off,Polynomial.eval_C_mul,mul_left_comm]

theorem ray_scale_zero {P : Set X} (h : Body P) {r : ℝ} (hr : 0 < r)
    {z : ℂ} {a u : X}
    (hz : Liu.ray (r⁻¹ • P + {a}) (axis u) z = 0) :
    Liu.ray P (axis u) (z / r) = 0 := by
  have ps := inv_pos.mpr hr
  have sh : Body (r⁻¹ • P + {a}) := by
    refine SignedCaps.shifted ⟨h.convex.smul _,h.compact.smul _,?_⟩ _
    rw [interior_smul₀ ps.ne']
    exact h.full.image _
  rw [Liu.ray] at hz
  have raw := (mul_eq_zero.mp hz).resolve_left
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr (vol_pos sh).ne'))
  change Fibre.laplace (r⁻¹ • P + {a}) (z • axis u) = 0 at raw
  have back : (fun y => y-a) '' (r⁻¹ • P + {a}) = r⁻¹ • P := by
    rw [add_singleton,image_image]
    simp
  have tr := Fibre.translate_laplace sh.compact (z • axis u) a
  rw [back,raw,mul_zero] at tr
  have sc := Measure.setIntegral_comp_smul_of_pos volume
    (fun x => Complex.exp ((z • axis u) x)) P ps
  unfold Fibre.laplace at tr
  rw [tr,smul_zero] at sc
  have e (x : X) : (z • axis u) (r⁻¹ • x) = ((z / r) • axis u) x := by
    change z * (⟪u,r⁻¹ • x⟫:ℂ) = z / r * (⟪u,x⟫:ℂ)
    rw [real_inner_smul_right,Complex.ofReal_mul,Complex.ofReal_inv,div_eq_mul_inv,mul_assoc]
  simp_rw [e] at sc
  exact mul_eq_zero_of_right _ sc

end Matheron.DoubleTilt
