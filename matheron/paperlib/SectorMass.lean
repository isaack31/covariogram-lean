import RealPole
import WeightedChords

/-! A perturbation tending to zero in operator norm changes the fibre
transform uniformly. A single real tilted mean then controls the error
relative to the full mass of the planar kernel. -/
open Set MeasureTheory MeasureTheory.Measure Filter Matheron.Boundary
open scoped NNReal Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (E ≃L[ℝ] (X × Y))

variable {K : Set E} {e : Frame} {D : Set X} {n : X} {v : ℕ → V}

def fibreFactor (K : Set E) (e : Frame) (v : V) :=
  fibreIntegral (e '' K) (fibreWeight e v)

theorem fibreFactor_close (hk : Body K) (e : Frame) (sm : Tendsto v atTop (𝓝 0)) :
    ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ y ∈ Prod.fst '' (e '' K),
      ‖fibreFactor K e (v j) y - (fibreVolume (e '' K) y:ℂ)‖ ≤ ε := by
  intro ε pos
  have k := hk.compact.image e.continuous
  obtain ⟨_,L,bd⟩ := fibreVolume_bounds k
  obtain ⟨M,up⟩ := hk.compact.exists_bound_of_continuousOn (continuous_id.continuousOn)
  let d := ε/(|L|+1)
  have pd : 0 < d := by unfold d; positivity
  obtain ⟨δ,pδ,lt⟩ := Metric.continuousAt_iff.mp
    (Complex.continuous_exp.continuousAt (x := 0)) d pd
  have lim := sm.norm.mul_const M
  rw [norm_zero,zero_mul] at lim
  filter_upwards [lim.eventually (gt_mem_nhds pδ)] with j hj y hy
  let S := sec4 (e '' K) y
  have fin : volume S < ⊤ := (sec4_compact k y).measure_lt_top
  have int : IntegrableOn (fun u => fibreWeight e (v j) (y,u)) S :=
    (((v j).continuous.comp (e.symm.continuous.comp
      (continuous_const.prodMk continuous_id))).cexp).continuousOn.integrableOn_compact
        (sec4_compact k y)
  have one : (fibreVolume (e '' K) y:ℂ) = ∫ _ in S, (1:ℂ) := by
    rw [setIntegral_const,Complex.real_smul,mul_one]; rfl
  rw [one,fibreFactor,fibreIntegral,← integral_sub int (integrableOn_const fin.ne)]
  refine (norm_setIntegral_le_of_norm_le_const fin (C := d) ?_).trans ?_
  · intro u hu
    have mem : e.symm (y,u) ∈ K := by
      obtain ⟨x,hx,eq⟩ := (show (y,u) ∈ e '' K from hu)
      rwa [← eq,e.symm_apply_apply]
    have close := lt (show dist (v j (e.symm (y,u))) 0 < δ by
      rw [dist_zero_right]
      exact ((v j).le_opNorm _).trans_lt
        ((mul_le_mul_of_nonneg_left (up _ mem) (norm_nonneg _)).trans_lt hj))
    rw [Complex.exp_zero,dist_eq_norm] at close
    exact close.le
  have l : volume.real S ≤ |L| + 1 := by
    have h := bd y hy
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans ((le_abs_self L).trans (le_add_of_nonneg_right one_pos.le)))
  exact (mul_le_mul_of_nonneg_left l pd.le).trans_eq (div_mul_cancel₀ _ (by positivity))

theorem fibreFactor_zero (hk : Body K) (proj : Prod.fst '' (e '' K) = D)
    {u : V} {w : ℂ} (zero : exponentialTransform K (u + w • baseAxis e n) = 0) :
    (∫ y in D, planeKernel D n w y * fibreFactor K e u y) = 0 := by
  obtain ⟨c,nz,eq⟩ := transform_fubini e hk
  let z := u + w • baseAxis e n
  have tr := eq z n 0
  have zw : (0:ℂ) • baseAxis e n = 0 := by ext1 x; exact zero_mul _
  rw [Complex.ofReal_zero,zw,add_zero,proj,show exponentialTransform K z = 0 from zero] at tr
  simp only [zero_smul,inner_zero_left,Real.exp_zero,Complex.ofReal_one,one_mul] at tr
  have null := (mul_eq_zero.mp tr.symm).resolve_left nz
  let a := Complex.exp (-w * supportValue D 0 n)
  rw [← mul_zero a,← null,← integral_const_mul]
  apply setIntegral_congr_fun (proj ▸ ((hk.compact.image e.continuous).image continuous_fst).measurableSet)
  intro y _
  dsimp only [fibreFactor,fibreIntegral]
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  have axis : baseAxis e n (e.symm (y,t)) = (⟪n,y⟫:ℂ) := by
    change (⟪n,(e (e.symm (y,t))).1⟫:ℂ) = _
    rw [e.apply_symm_apply]
  have add : z (e.symm (y,t)) = u (e.symm (y,t)) + w * (⟪n,y⟫:ℂ) := by
    rw [← axis]; rfl
  rw [planeKernel,decay,fibreWeight,fibreWeight,add,← Complex.exp_add]
  unfold a
  rw [← Complex.exp_add,Complex.ofReal_sub]
  congr 1
  ring

theorem kernel_weight (hd : Body D) (n : X) (w : ℂ) (q : X → ℝ) :
    (∫ y in D, ‖planeKernel D n w y‖ * q y) =
      (∫ y in D, ‖planeKernel D n w y‖) * tiltedMean D n q w.re := by
  have eq (y : X) : ‖planeKernel D n w y‖ =
      Real.exp (-(w.re*supportValue D 0 n)) * Real.exp ⟪w.re • n,y⟫ := by
    rw [planeKernel,norm_decay,real_inner_smul_left,← Real.exp_add]
    congr 1
    ring
  simp_rw [eq,mul_assoc]
  rw [integral_const_mul,integral_const_mul,tiltedMean,mul_assoc,
    show (∫ y in D, Real.exp ⟪w.re • n,y⟫) = laplace D (w.re • n) from rfl,
    mul_div_cancel₀ _ (hd.laplace_pos _).ne']

end Matheron.Contact
