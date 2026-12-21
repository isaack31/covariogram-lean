import FibrePowers

/-! Lower logarithmic means of the leading coefficients on the same
sequence of real dilations as the original factors. -/
open Set MeasureTheory Filter Polynomial Matheron.Contact Matheron.Liu
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
local notation "X₄" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (E ≃L[ℝ] (X₂ × X₄))
variable {K : Set E} {e : Frame} {x : X₂} {P : ℂ → ℂ[X]} {i j : V}
    {f g : V → ℂ} {p q v : E} {d l : ℕ} {k : ℕ → ℕ} {b : C(E,ℝ)}

/-- A logarithmic mean on the original sequence. No subsequence
is extracted when the transverse vector or the contacts change. -/
def rayMean (k : ℕ → ℕ) (H : ℝ → ℂ) (n : ℕ) : ℝ :=
  (Scales.grid (k n)).avg (fun t => Real.log ‖H t‖ / t)

def lowerMean (k : ℕ → ℕ) (H : ℝ → ℂ) (a : ℝ) : Prop :=
  (∀ᶠ t : ℝ in atTop, H t ≠ 0) ∧ ∀ r < a, ∀ᶠ n in atTop, r ≤ rayMean k H n

private theorem mean_lower {A : C(E,ℝ)} {H : ℝ → ℂ} {r c C : ℝ}
    (hk : StrictMono k) (lim : GrowthLimit k A b) (gap : r + b v < c)
    (low : ∀ᶠ t : ℝ in atTop, Real.exp (c*t) ≤ Real.exp (C + A (t • v)) * ‖H t‖) :
    (∀ᶠ t : ℝ in atTop, H t ≠ 0) ∧ ∀ᶠ n in atTop, r ≤ rayMean k H n := by
  have nz : ∀ᶠ t : ℝ in atTop, H t ≠ 0 := by
    filter_upwards [low] with t ht zero
    rw [zero,norm_zero,mul_zero] at ht
    exact (Real.exp_pos _).not_ge ht
  refine ⟨nz,?_⟩
  let s := Scales.grid ∘ k
  have esc : Scales.Escapes s := Scales.grid_escapes.comp hk
  have loss : Tendsto (fun n => (s n).avg (fun t => (C + A 0) / t)) atTop (𝓝 0) :=
    esc.limit (tendsto_id.const_div_atTop _)
  have main : Tendsto (fun n => (s n).rate A v) atTop (𝓝 (b v)) := lim.conv v
  have total := main.add loss
  rw [add_zero] at total
  obtain ⟨R,hR⟩ := eventually_atTop.1 (low.and nz)
  filter_upwards [esc R,total.eventually (gt_mem_nhds (show b v < c - r by linarith))]
    with n hn small
  have bd : c ≤ (s n).rate A v + (s n).avg (fun t => (C + A 0) / t) + rayMean k H n := by
    rw [Scales.rate_apply,← Scales.add]
    change c ≤ (s n).avg _ + (s n).avg (fun t => Real.log ‖H t‖ / t)
    rw [← Scales.add]
    refine ((s n).const c).symm.trans_le ((s n).mono ?_)
    intro i hi
    obtain ⟨h,ne⟩ := hR _ (hn i hi)
    have le := Real.log_le_log (Real.exp_pos _) h
    rw [Real.log_exp,Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr ne),
      Real.log_exp] at le
    rw [← add_div,← add_div,le_div_iff₀ ((s n).pos i)]
    linarith only [le]
  change (s n).rate A v + (s n).avg (fun t => (C + A 0) / t) < c - r at small
  linarith only [bd,small]

/-- Every point of the physical fibre gives a lower bound. The
complementary jet is estimated using a shift of the original factor. -/
theorem fibre_mean_lower (row : TiltRow K f g p q i j d l (Liu.axis v) (fibreRatio K e x) P)
    (hK : Body K) (pos : 0 < fibreVolume (e '' K) x) (real : ∃ w, i = Liu.axis w)
    (nz : (P 0).coeff d ≠ 0) (hk : StrictMono k) (growth : AxisGrowth g k b)
    (ag : Along (recentered g q) j l) (rj : ∃ w, j = Liu.axis w) (sh : ShiftBound g)
    {z : E} (hz : z ∈ K) (ex : (e z).1 = x) :
    lowerMean k (fun t => (P t).coeff d) (⟪v,z⟫ - ⟪v,p⟫ - b v) := by
  obtain ⟨A,ax,lim⟩ := growth.recenter q
  obtain ⟨B,hB⟩ := ag.jet_bound rj (sh.recenter q)
  let a := ⟪v,z⟫ - ⟪v,p⟫ - b v
  have step (r : ℝ) (hr : r < a) :
      (∀ᶠ t : ℝ in atTop, (P t).coeff d ≠ 0) ∧
      ∀ᶠ n in atTop, r ≤ rayMean k (fun t => (P t).coeff d) n := by
    let ε := (a-r)/3
    have pe : 0 < ε := by unfold ε; linarith
    obtain ⟨M,hM⟩ := fibre_lower e hK pos hz ex (sub_lt_self ⟪v,z⟫ pe)
    have gap : r + (b - tiltRate q) v < ⟪v,z⟫ - ⟪v,p+q⟫ - 2*ε := by
      change r + (b v - ⟪v,q⟫) < _
      rw [inner_add_right]
      unfold ε a
      unfold a at hr
      linarith
    apply mean_lower (C := B - M) hk lim gap
    filter_upwards [fibre_subexp row hK pos real nz pe,eventually_ge_atTop (0:ℝ)] with t ht pt
    have low := mul_le_mul_of_nonneg_right (hM t pt)
      (norm_nonneg (Complex.exp (-(Liu.axis (t • v) (p+q)))))
    have id := row.product 0 t
    dsimp only at id
    rw [show (0:ℂ) • i = 0 from zero_smul ℂ i,zero_add,axis_scale] at id
    rw [← norm_mul] at low
    erw [id,norm_mul,Complex.norm_exp] at low
    have top := mul_le_mul (hB (t • v)) ht (norm_nonneg _) (by positivity)
    have bd := low.trans top
    rw [ax,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,← Real.exp_add,
      ← Real.exp_add,← mul_assoc,← Real.exp_add] at bd
    change Real.exp (M + (⟪v,z⟫ - ε)*t + (-(⟪t • v,p+q⟫:ℂ)).re) ≤ _ at bd
    rw [Complex.neg_re,Complex.ofReal_re,real_inner_smul_left] at bd
    apply (mul_le_mul_iff_right₀ (Real.exp_pos (M+ε*t))).mp
    rw [← Real.exp_add,← mul_assoc,← Real.exp_add]
    convert bd using 2 <;> ring
  exact ⟨(step (a-1) (sub_lt_self _ zero_lt_one)).1,fun r hr => (step r hr).2⟩

end Matheron.Boundary
