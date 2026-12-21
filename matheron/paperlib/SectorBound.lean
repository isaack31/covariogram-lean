import SectorMass

/-! No curvature ratio is needed away from the imaginary axis. -/
open Set MeasureTheory MeasureTheory.Measure Filter Matheron.Boundary
open scoped NNReal Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (E ≃L[ℝ] (X × Y))

variable {K : Set E} {e : Frame} {D : Set X} {n : X} {hd : Body D}
  {w : ℂ} {m ε : ℝ} {u : V}

private theorem zero_bound (hk : Body K) (hD : Body D) (proj : Prod.fst '' (e '' K) = D)
    (unit : ‖n‖ = 1) (pm : 0 < m)
    (close : ∀ y ∈ D, ‖fibreFactor K e u y - (fibreVolume (e '' K) y:ℂ)‖ ≤ ε)
    (zero : exponentialTransform K (u + w • baseAxis e n) = 0) :
    m * ‖chordIntegral D n w‖ ≤
      (ε + tiltedMean D n (fun y => |fibreVolume (e '' K) y - m|) w.re) *
        (chordIntegral D n w.re).re := by
  let G := planeKernel D n w
  let q := fibreVolume (e '' K)
  let d (y : X) := |q y-m|
  have k := hk.compact.image e.continuous
  have int := (fibreVolume_bounds k).1
  have iw : IntegrableOn (fibreFactor K e u) (Prod.fst '' (e '' K)) := (fibreIntegral_bounds k
    (show Continuous (fibreWeight e u) from (u.continuous.comp e.symm.continuous).cexp)).1
  rw [proj] at int iw
  have id : IntegrableOn d D :=
    (int.sub (integrableOn_const hD.compact.measure_lt_top.ne (C := m))).abs
  have cg : Continuous G := planeKernel_continuous _ _ _
  have ig : IntegrableOn G D := cg.continuousOn.integrableOn_compact hD.compact
  have igd := id.continuousOn_mul cg.norm.continuousOn hD.compact
  have ineq : ‖∫ y in D, G y * (m:ℂ) - G y * fibreFactor K e u y‖ ≤
      ∫ y in D, ‖G y‖ * ε + ‖G y‖ * d y := by
    refine norm_integral_le_of_norm_le ((ig.norm.mul_const ε).add igd) ?_
    filter_upwards [ae_restrict_mem hD.compact.measurableSet] with y hy
    rw [← mul_sub,norm_mul,← mul_add,norm_sub_rev (m:ℂ)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have h := norm_sub_le_norm_sub_add_norm_sub (fibreFactor K e u y) (q y:ℂ) (m:ℂ)
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
    exact h.trans (add_le_add_left (close y hy) _)
  rw [integral_sub (ig.mul_const _) (iw.continuousOn_mul cg.continuousOn hD.compact),
    integral_mul_const,integral_add (ig.norm.mul_const ε) igd,integral_mul_const] at ineq
  unfold G at ineq
  rw [fibreFactor_zero hk proj zero,sub_zero,norm_mul,Complex.norm_real,Real.norm_of_nonneg pm.le,
    planeKernel_integral hD unit,kernel_weight hD,planeKernel_mass hD unit] at ineq
  rw [mul_comm m,add_mul,mul_comm ε,mul_comm (tiltedMean _ _ _ _)]
  exact ineq

private theorem sector_region {C d : ℝ} (hd : 0 < d) (pc : 0 < C) (bd : ‖w‖ ≤ C*w.re)
    (large : 2 + 2*|Real.log (8*(1+C))| ≤ d*w.re) : LogRegion (d*w) := by
  let x := d*w.re
  have two : 2 ≤ x := by unfold x; linarith [abs_nonneg (Real.log (8*(1+C)))]
  have px : 0 < x := by linarith
  rw [LogRegion,Complex.re_ofReal_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hd.le]
  refine ⟨two,?_⟩
  have up : 4*(1+d*‖w‖) ≤ 8*(1+C)*(x/2) := by
    have le : d*‖w‖ ≤ C*x := by
      unfold x
      exact (mul_le_mul_of_nonneg_left bd hd.le).trans_eq (by ring)
    linarith
  have h := Real.log_le_log (by positivity) up
  rw [Real.log_mul (by positivity : 8*(1+C) ≠ 0) (by positivity : x/2 ≠ 0)] at h
  change _ ≤ x
  have ht : 2+2*|Real.log (8*(1+C))| ≤ x := large
  linarith [Real.log_le_sub_one_of_pos (half_pos px),le_abs_self (Real.log (8*(1+C)))]


/-- In a fixed closed sector of the right half-plane a single real
tilt excludes all sufficiently large zeros, including a vanishing
complex perturbation in the ambient space. -/
theorem RealContact.sector (real : RealContact K e D hd n) (unit : ‖n‖ = 1)
    {C : ℝ} (pc : 0 < C) {v : ℕ → V} {z : ℕ → ℂ}
    (small : Tendsto v atTop (𝓝 0)) (large : Tendsto (fun j => (z j).re) atTop atTop)
    (bound : ∀ᶠ j in atTop, ‖z j‖ ≤ C*(z j).re) :
    ∀ᶠ j in atTop, exponentialTransform K (v j + z j • baseAxis e n) ≠ 0 := by
  obtain ⟨p,hp,face,avg⟩ := real.limit
  let m := fibreVolume (e '' K) p
  let d (y : X) := |fibreVolume (e '' K) y - m|
  let δ := m / (4*C^2)
  have pm : 0 < m := hp
  have pos : 0 < δ := by unfold δ; positivity
  have err : Tendsto (tiltedMean D n d) atTop (𝓝 0) :=
    tilt_absolute (real.body.compact.image e.continuous) hd real.proj face avg
  have close := fibreFactor_close real.body e small δ pos
  rw [real.proj] at close
  have width := (middle_chord hd unit).1
  have late := (large.const_mul_atTop width).eventually
    (eventually_ge_atTop (2 + 2*|Real.log (8*(1+C))|))
  filter_upwards [bound,late,close,large.eventually (eventually_gt_atTop 0),
    (err.comp large).eventually (gt_mem_nhds pos)] with j bd big cl pr lo
  intro zero
  have region := sector_region width pc bd big
  have est := zero_bound real.body hd real.proj unit pm cl zero
  have loss : δ + tiltedMean D n d (z j).re ≤ 2*δ := by
    change tiltedMean D n d (z j).re < δ at lo
    linarith
  have rel : ‖(0:ℂ)-chordIntegral D n (z j)‖ ≤
      (2*δ/m)*(chordIntegral D n (z j).re).re := by
    rw [zero_sub,norm_neg,div_mul_eq_mul_div,le_div_iff₀ pm,mul_comm _ m]
    exact est.trans (mul_le_mul_of_nonneg_right loss (log_chord_comparison hd unit region).1.le)
  have cmp : 4*‖z j‖^2*(2*δ/m) < 3*(z j).re^2 := by
    calc
      _ ≤ 4*(C*(z j).re)^2*(2*δ/m) := by gcongr
      _ = 2*(z j).re^2 := by unfold δ; field_simp
      _ < _ := by gcongr; norm_num
  exact log_chord_stability hd unit region cmp rel rfl

end Matheron.Contact
