import HighRays
import CapRows

/-! Compactness of the frequency direction and phase. The cap normalization
and the amplitude can be chosen after extraction and after taking a further
subsequence. -/
open Set MeasureTheory Filter Metric Matheron.Liu
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact

local notation "X" => EuclideanSpace ℝ (Fin 6)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "V" => (X →L[ℝ] ℂ)
variable {K L : Set X} {f g : V → ℂ}

private theorem positive_width (hK : Body K) {n : X} (hn : ‖n‖ = 1) :
    0 < supportValue K 0 n + supportValue K 0 (-n) := by
  obtain ⟨x,hx⟩ := hK.full
  obtain ⟨r,hr,incl⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hy : x + (r/2) • n ∈ K := by
    apply incl
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,hn,mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have a := hK.le_support 0 n hy
  have b := hK.le_support 0 (-n) (interior_subset hx)
  simp only [sub_zero,inner_neg_left,inner_add_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,hn] at a b
  linarith

/-- The selected sequence retains its original arguments, including the
complex perturbations. Only the directions and the frequencies are rescaled. -/
structure FrequencyPath (K : Set X) (g : V → ℂ) (z : ℕ → V) where
  index : ℕ → ℕ
  strict : StrictMono index
  normal : ℕ → X
  unit : ∀ j, ‖normal j‖ = 1
  rate : ℕ → ℝ
  high : Tendsto rate atTop atTop
  phase : ℂ
  modulus : ‖phase‖ = 1
  limit : Tendsto (fun j => Complex.exp (↑(-rate j *
    (supportValue K 0 (normal j) + supportValue K 0 (-normal j))) * Complex.I)) atTop (𝓝 phase)
  zeros : ∀ j, g (z (index j)) = 0

theorem extract_path (K : Set X) (v : ℕ → V) (u : ℕ → X) (w : ℕ → ℂ)
    (hu : ∀ j, 1 ≤ ‖u j‖) (rise : Tendsto (fun j => (w j).im) atTop atTop)
    (hit : ∀ j, g (v j + w j • axis (u j)) = 0) :
    ∃ H : FrequencyPath K g (fun j => v j + w j • axis (u j)),
      (∀ j, H.normal j = ‖u (H.index j)‖⁻¹ • u (H.index j)) ∧
      (∀ j, H.rate j = (w (H.index j)).im * ‖u (H.index j)‖) ∧
      (∀ j, v (H.index j) + w (H.index j) • axis (u (H.index j)) =
        v (H.index j) + (w (H.index j) * (‖u (H.index j)‖:ℂ)) • axis (H.normal j)) := by
  let n (j : ℕ) := ‖u j‖⁻¹ • u j
  let r (j : ℕ) := (w j).im * ‖u j‖
  have pos (j) : 0 < ‖u j‖ := zero_lt_one.trans_le (hu j)
  have unit (j) : ‖n j‖ = 1 := by
    unfold n
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pos j)),inv_mul_cancel₀ (pos j).ne']
  have high : Tendsto r atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ rise
    filter_upwards [rise.eventually (eventually_ge_atTop (0:ℝ))] with j hj
    exact le_mul_of_one_le_right hj (hu j)
  let a (j : ℕ) := Complex.exp (↑(-r j *
    (supportValue K 0 (n j) + supportValue K 0 (-n j))) * Complex.I)
  have on (j) : a j ∈ sphere (0:ℂ) 1 :=
    mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I _)
  obtain ⟨p,hp,k,hk,conv⟩ := (isCompact_sphere (0:ℂ) 1).tendsto_subseq on
  refine ⟨⟨k,hk,n ∘ k,fun _ => unit _,r ∘ k,high.comp hk.tendsto_atTop,p,
    mem_sphere_zero_iff_norm.mp hp,conv,fun _ => hit _⟩,fun _ => rfl,fun _ => rfl,?_⟩
  intro j
  change v (k j) + w (k j) • axis (u (k j)) =
    v (k j) + (w (k j) * (‖u (k j)‖:ℂ)) • axis (n (k j))
  rw [mul_smul,axis_scale,show ‖u (k j)‖ • n (k j) = u (k j) from
    smul_inv_smul₀ (pos _).ne' _]

variable {z : ℕ → V}

def FrequencyPath.sweep (H : FrequencyPath K g z) (hK : Body K)
    {k : ℕ → ℕ} (mono : StrictMono k) (lift : Y →L[ℝ] X)
    {scale : ℕ → ℝ} (large : Tendsto scale atTop atTop) {d : ℝ} (hd : 0 < d) :
    NormalSweep K Y (d * H.phase) where
  normal := H.normal ∘ k
  unit _ := H.unit _
  lift := lift
  rate := H.rate ∘ k
  high := H.high.comp mono.tendsto_atTop
  scale := scale
  large := large
  width j := supportValue K 0 (H.normal (k j)) + supportValue K 0 (-H.normal (k j))
  width_eq _ := rfl
  positive _ := positive_width hK (H.unit _)
  phase := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hd.le,H.modulus,mul_one,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hd.ne')]
    exact H.limit.comp mono.tendsto_atTop

theorem FrequencyPath.common (H : FrequencyPath K g z) (F : Factorization K L f g) (j : ℕ) :
    exponentialTransform K (z (H.index j)) = 0 ∧ exponentialTransform L (-z (H.index j)) = 0 := by
  simp [F.left,F.right,H.zeros]

theorem FrequencyPath.common_left (H : FrequencyPath K f z) (F : Factorization K L f g) (j : ℕ) :
    exponentialTransform K (z (H.index j)) = 0 ∧ exponentialTransform L (z (H.index j)) = 0 := by
  simp [F.left,F.right,H.zeros]

end Matheron.Contact
