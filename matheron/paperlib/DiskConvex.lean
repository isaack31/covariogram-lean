import AnalyticDisk
import QuadraticContact

open Filter Set Metric Real InnerProductSpace
open scoped Topology
noncomputable section
namespace Matheron.Liu

/-- Mean of the quadratic and linear terms on the unit circle. -/
private theorem polynomial_mean (a b c : ℝ) :
    circleAverage (fun z : ℂ => 2 * z.re^2 * a + z.re * b - c) 0 1 = a - c := by
  let f (z : ℂ) := (1+z^2) * (a:ℂ) + z * (b:ℂ) - (c:ℂ)
  have h : HarmonicOnNhd (fun z => (f z).re) (closedBall 0 |(1 : ℝ)|) := by
    intro w _
    exact (show AnalyticAt ℂ f w by unfold f; fun_prop).harmonicAt_re
  refine (circleAverage_congr_sphere (f₂ := fun z => (f z).re) ?_).trans
    (h.circleAverage_eq.trans (by simp [f]))
  intro w hw
  have n : ‖w‖ = 1 := by simpa [mem_sphere] using hw
  have sq := Complex.sq_norm w
  rw [n,Complex.normSq_apply] at sq
  simp only [f,pow_two,Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.one_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  linear_combination a * (-sq)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : C(E,ℝ)}

/-- A negative quadratic upper support is incompatible with the disk
test. Its rescaled positive error vanishes except at two points. -/
private theorem no_contact (h : DiskInequality a)
    (scale : ∀ t : ℝ, 0 < t → ∀ u, a (t • u) = t * a u)
    (x y : E) {m c δ : ℝ} (hc : 0 < c) (hd : 0 < δ)
    (upper : ∀ s : ℝ, |s| ≤ δ → a (x + s • y) ≤ a x + m*s - c*s^2) : False := by
  obtain ⟨e,M,he,bound,van,err⟩ := compact_error scale x y hd upper
  let p (n : ℕ) (z : ℂ) := e (((n:ℝ)+1) * z.re)
  have cp (n : ℕ) : Continuous (p n) :=
    he.comp (continuous_const.mul Complex.continuous_re)
  have t : Tendsto (fun n => circleAverage (p n) 0 1) atTop (𝓝 0) := by
    refine circle_vanish cp (M := M) (fun _ _ _ => bound _) ?_
    intro z _ nz
    have big : Tendsto (fun n : ℕ => ((n:ℝ)+1) * |z.re|) atTop atTop :=
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const
        (abs_pos.mpr nz)
    apply tendsto_const_nhds.congr'
    filter_upwards [big.eventually (eventually_ge_atTop δ⁻¹)] with n hn
    exact (van _ (by rw [abs_mul,abs_of_pos (by positivity : 0 < (n:ℝ)+1)]; exact hn)).symm
  obtain ⟨n,hn⟩ := (t.eventually (gt_mem_nhds (by positivity : 0 < 2*c))).exists
  let r := (n:ℝ)+1
  have hr : 0 < r := by unfold r; positivity
  let P (z : ℂ) := 2 * z.re^2 * a x + z.re * (2*m/r) - 2*c/r^2
  have hp : Continuous P := by unfold P; fun_prop
  have hc' : Continuous (r⁻¹^2 • p n) := continuous_const.smul (cp n)
  have avg := h x (r⁻¹ • y) (P + r⁻¹^2 • p n) (hp.add hc')
  have cmp (z : ℂ) (_ : z ∈ sphere (0:ℂ) 1) (nz : z.re ≠ 0) :
      2 * z.re^2 * a (x + z.re⁻¹ • r⁻¹ • y) ≤ (P + r⁻¹^2 • p n) z := by
    have b := mul_le_mul_of_nonneg_left (err (r*z.re) (mul_ne_zero hr.ne' nz)) (sq_nonneg r⁻¹)
    rw [mul_inv_rev,← smul_smul] at b
    change 2 * z.re^2 * a (x + z.re⁻¹ • r⁻¹ • y) ≤ P z + r⁻¹^2 * e (r*z.re)
    unfold P
    convert b using 1 <;> field_simp
  specialize avg cmp
  rw [circleAverage_add hp.continuousOn.circleIntegrable' hc'.continuousOn.circleIntegrable',
    circleAverage_smul,smul_eq_mul] at avg
  have id : circleAverage P 0 1 = a x - 2*c/r^2 := polynomial_mean _ _ _
  rw [id,inv_pow,← div_eq_inv_mul] at avg
  have small := div_lt_div_of_pos_right (show circleAverage (p n) 0 1 < 2*c from hn)
    (sq_pos_of_pos hr)
  linarith

theorem DiskInequality.subadditive (h : DiskInequality a)
    (scale : ∀ t : ℝ, 0 < t → ∀ u, a (t • u) = t * a u)
    (u v : E) : a (u + v) ≤ a u + a v := by
  by_contra! bad
  let x := (2:ℝ)⁻¹ • (u+v)
  let y := (2:ℝ)⁻¹ • (v-u)
  let φ (s : ℝ) := a (x + s • y)
  have cont : Continuous φ := a.continuous.comp
    (continuous_const.add (continuous_id.smul continuous_const))
  have gap : φ (-1) + φ 1 < 2 * φ 0 := by
    unfold φ
    rw [show x + (-1:ℝ) • y = u by unfold x y; module,
      show x + (1:ℝ) • y = v by unfold x y; module,zero_smul,add_zero]
    unfold x
    rw [scale _ (by norm_num)]
    linarith
  obtain ⟨t,m,c,δ,hc,hd,upper⟩ := quadratic_contact cont gap
  apply no_contact h scale (x+t • y) y (m := m) hc hd
  intro s hs
  rw [add_assoc,← add_smul]
  exact upper s hs

end Matheron.Liu
