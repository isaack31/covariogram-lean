import RealSlope
import ZeroSector
import TiltZeros

/-! A fixed real tilt and a fixed unit direction can be kept along an
entire sequence of zeros at positive frequencies tending to infinity. -/
open Set MeasureTheory Filter Module
open scoped Topology RealInnerProductSpace ComplexConjugate
noncomputable section
namespace Matheron.Liu

local notation "X" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (X →L[ℝ] ℂ)
variable {K L : Set X} {b : C(X,ℝ)} {g : V → ℂ}

theorem sector_six (hK : Body K) (v : V) (u : X) (w : ℂ)
    (small : ∀ x ∈ K, ‖v x‖ ≤ 1/4) (hz : exponentialTransform K (v + w • axis u) = 0) :
    |w.re| ≤ 512*|w.im| ∧ ‖w‖ ≤ 513*|w.im| := by
  have bound := zero_sector hK u w v small hz
  rw [finrank_euclideanSpace_fin] at bound
  norm_num at bound
  have le : ‖w‖ ≤ |w.re| + |w.im| := by
    calc
      _ = ‖(w.re:ℂ) + w.im * Complex.I‖ := by rw [Complex.re_add_im]
      _ ≤ _ := (norm_add_le _ _).trans (by
        rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real]
        exact le_rfl)
  exact ⟨bound,by linarith⟩

theorem large_frequency (hK : Body K) (div : TransformDivisor K g)
    (herm : ∀ z, g (bar z) = conj (g z)) {v : V} (real : bar v = v)
    (small : ∀ x ∈ K, ‖v x‖ ≤ 1/4) {u : X}
    (zeros : ∀ R : ℝ, ∃ w : ℂ, R < ‖w‖ ∧ g (v + w • axis u) = 0) (M : ℝ) :
    ∃ w : ℂ, M < w.im ∧ |w.re| ≤ 512*w.im ∧ g (v + w • axis u) = 0 := by
  obtain ⟨w,large,h⟩ := zeros (513*M)
  obtain ⟨_,_,product⟩ := div
  have ⟨bound,le⟩ := sector_six hK v u w small (by rw [product,h,zero_mul])
  have im : M < |w.im| := by linarith
  rcases le_total 0 w.im with pos|neg
  · rw [abs_of_nonneg pos] at bound im
    exact ⟨w,im,bound,h⟩
  rw [abs_of_nonpos neg] at bound im
  have e : v + conj w • axis u = bar (v + w • axis u) := by
    ext1 x
    have r : conj (v x) = v x := by rw [← bar_apply,real]
    change v x + conj w * (⟪u,x⟫:ℂ) = conj (v x + w * (⟪u,x⟫:ℂ))
    rw [map_add,map_mul,r,Complex.conj_ofReal]
  exact ⟨conj w,im,bound,by rw [e,herm,h,map_zero]⟩

def HighRays (g : V → ℂ) (b : C(X,ℝ)) : Prop :=
  ∃ (B : OrthonormalBasis (Fin 2) ℝ (directions (summand b))ᗮ)
    (v : ℕ → V) (S : Set ℝ), Tendsto v atTop (𝓝 0) ∧ (∀ j, bar (v j) = v j) ∧
    S.Countable ∧ ∀ t ∉ S, ∃ n : X, ‖n‖ = 1 ∧ n ∈ (directions (summand b))ᗮ ∧
      (∃ c > (0:ℝ), n = c • ((B 0 : X) + t • (B 1 : X))) ∧
      ∀ j, ∃ w : ℕ → ℂ, Tendsto (fun i => (w i).im) atTop atTop ∧
        ∀ i, |(w i).re| ≤ 512*(w i).im ∧ g (v j + w i • axis n) = 0

theorem FixedRays.high (rays : FixedRays g b) (hK : Body K) (div : TransformDivisor K g)
    (herm : ∀ z, g (bar z) = conj (g z)) : HighRays g b := by
  obtain ⟨B,v,S,lim,real,few,rays⟩ := rays
  obtain ⟨C,hC⟩ := hK.compact.exists_bound_of_continuousOn (continuous_id.continuousOn)
  have small : Tendsto (fun j => ‖v j‖ * C) atTop (𝓝 0) := by
    simpa only [norm_zero,zero_mul] using lim.norm.mul_const C
  obtain ⟨N,hN⟩ := eventually_atTop.1 (small.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)))
  refine ⟨B,fun j => v (j+N),S,lim.comp (tendsto_add_atTop_nat N),fun j => real _,few,?_⟩
  intro t good
  let u := (B 0 : X) + t • (B 1 : X)
  have pos : 0 < ‖u‖ := by
    apply norm_pos_iff.mpr
    intro z
    have o : ⟪(B 0 : X),(B 1 : X)⟫ = 0 := B.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
    have one : ‖(B 0 : X)‖ = 1 := B.orthonormal.1 _
    have h := congrArg (fun x : X => ⟪(B 0 : X),x⟫) z
    simp [u,inner_add_right,real_inner_smul_right,one,o] at h
  let n := ‖u‖⁻¹ • u
  have sub : u ∈ (directions (summand b))ᗮ :=
    Submodule.add_mem _ (B 0).property (Submodule.smul_mem _ t (B 1).property)
  refine ⟨n,by unfold n; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),
    inv_mul_cancel₀ pos.ne'],Submodule.smul_mem _ _ sub,⟨_,inv_pos.mpr pos,rfl⟩,?_⟩
  intro j
  have sm (x : X) (hx : x ∈ K) : ‖v (j+N) x‖ ≤ 1/4 :=
    ((v _).le_opNorm x).trans ((mul_le_mul_of_nonneg_left (hC x hx) (norm_nonneg _)).trans
      (hN (j+N) (Nat.le_add_left _ _)).le)
  have unbounded (R : ℝ) : ∃ w : ℂ, R < ‖w‖ ∧ g (v (j+N) + w • axis n) = 0 := by
    obtain ⟨w,large,h⟩ := rays t good (j+N) (R/‖u‖)
    refine ⟨w * (‖u‖:ℂ),?_,?_⟩
    · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg pos.le]
      exact (div_lt_iff₀ pos).mp large
    rw [mul_smul,axis_scale,show ‖u‖ • n = u by exact smul_inv_smul₀ pos.ne' u]
    exact h
  choose w hw bd zero using fun i : ℕ => large_frequency hK div herm (real _) sm unbounded (i:ℝ)
  exact ⟨w,tendsto_atTop_mono (fun j => (hw j).le) tendsto_natCast_atTop_atTop,
    fun j => ⟨bd j,zero j⟩⟩

end Matheron.Liu
