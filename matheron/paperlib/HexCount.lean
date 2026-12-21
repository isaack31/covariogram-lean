import NormalTail
import TurnBranches
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! The limiting sine has one simple zero in the fixed normal disk.
Rouché counts the product, so a clear second factor forces exactly one
zero, with multiplicity, for the first factor. -/
open Set Metric Filter Complex
open scoped Real Topology Classical
noncomputable section
namespace Matheron.DoubleTilt.Turn

variable {A B : ℕ → ℂ → ℂ → ℂ} {r : ℝ}

private theorem sine_disk (small : r < π/2) (z : ℂ)
    (hz : z ∈ closedBall (0:ℂ) r) (hit : sin z = 0) : z = 0 := by
  obtain ⟨k,eq⟩ := Complex.sin_eq_zero_iff.mp hit
  have real : z = (((k:ℝ)*π:ℝ):ℂ) := by push_cast; exact eq
  have le := mem_closedBall_zero_iff.mp hz
  rw [real,norm_real,Real.norm_eq_abs] at le
  have bd := abs_le.mp le
  have zero : Real.sin ((k:ℝ)*π) = 0 := Real.sin_int_mul_pi k
  have eq0 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith : -π < (k:ℝ)*π)
    (by linarith : (k:ℝ)*π < π)).mp zero
  rw [real,eq0,ofReal_zero]

private theorem sine_disk_count (hr : 0 < r) (small : r < π/2) : count sin r = 1 := by
  have sub : (↑({0} : Finset ℂ) : Set ℂ) ⊆ ball (0:ℂ) r := by
    simpa using mem_ball_self (x := (0:ℂ)) hr
  have cover (z : ℂ) (hz : z ∈ closedBall (0:ℂ) r) (hit : sin z = 0) :
      z ∈ ({0} : Finset ℂ) := Finset.mem_singleton.mpr (sine_disk small z hz hit)
  have simple : deriv sin 0 ≠ 0 := by rw [(hasDerivAt_sin 0).deriv,cos_zero]; exact one_ne_zero
  rw [count_on cover sub,Finset.sum_singleton,analyticOrderNatAt,
    (differentiable_sin.analyticAt 0).analyticOrderAt_eq_one_of_zero_deriv_ne_zero sin_zero simple]
  rfl

private theorem product_normal_count (lim : SineLimit A B)
    (da : ∀ n, Differentiable ℂ (Function.uncurry (A n)))
    (db : ∀ n, Differentiable ℂ (Function.uncurry (B n))) (hr : 0 < r) (small : r < π/2) :
    ∀ᶠ n in atTop, count (A n 0 * B n 0) r = 1 ∧
      ∀ z ∈ sphere (0:ℂ) r, A n 0 z * B n 0 z ≠ 0 := by
  let axis := fun z : ℂ => ((0:ℂ),z)
  have limits := tendstoLocallyUniformly_iff_forall_isCompact.mp
    (TendstoLocallyUniformly.comp lim axis (by unfold axis; fun_prop))
    _ (isCompact_sphere (0:ℂ) r)
  have edge : (r:ℂ) ∈ sphere (0:ℂ) r := by simp [abs_of_pos hr]
  obtain ⟨w,hw,low⟩ := (isCompact_sphere (0:ℂ) r).exists_isMinOn ⟨_,edge⟩
    differentiable_sin.continuous.norm.continuousOn
  have pos : 0 < ‖sin w‖ := by
    apply norm_pos_iff.mpr
    intro hit
    have eq := sine_disk small w (sphere_subset_closedBall hw) hit
    rw [eq,mem_sphere_zero_iff_norm,norm_zero] at hw
    exact hr.ne hw
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp limits _ pos] with n hn
  have near (z : ℂ) (hz : z ∈ sphere (0:ℂ) r) :
      ‖sin z - A n 0 z * B n 0 z‖ < ‖sin z‖ := by
    have e := hn z hz
    change dist (sinc 0 * sin z) (A n 0 z * B n 0 z) < ‖sin w‖ at e
    rw [sinc_zero,one_mul,dist_eq_norm] at e
    exact e.trans_le (low hz)
  constructor
  · refine Eq.trans ?_ (sine_disk_count hr small)
    symm
    exact TauCeti.rouche (f := sin) (g := A n 0 * B n 0)
      (fun z _ => differentiable_sin.analyticAt z)
      (fun z _ => ((vertical_slice (da n) 0).mul (vertical_slice (db n) 0)).analyticAt z) near
  intro z hz hit
  have lt := near z hz
  rw [hit,sub_zero] at lt
  exact lt.false

theorem normal_count (lim : SineLimit A B)
    (da : ∀ n, Differentiable ℂ (Function.uncurry (A n)))
    (db : ∀ n, Differentiable ℂ (Function.uncurry (B n)))
    (hr : 0 < r) (small : r < Real.pi / 2) :
    ∀ᶠ n in atTop, ∀ {a : ℂ → ℂ} {s : ℂ}, Differentiable ℂ a → s ≠ 0 →
      (∀ z, A n 0 z = s * a z) → Clear (B n) 0 0 r → count a r = 1 := by
  filter_upwards [product_normal_count lim da db hr small] with n data
  intro a s ha hs eq clear
  let g := fun z => s * B n 0 z
  have dg : Differentiable ℂ g := (differentiable_const s).mul (vertical_slice (db n) 0)
  have ident : A n 0 * B n 0 = a * g := by
    funext z
    simp only [Pi.mul_apply,eq,g]
    ring
  have free (z : ℂ) (hz : z ∈ sphere (0:ℂ) r) : a z * g z ≠ 0 := by
    change (a * g) z ≠ 0
    rw [← ident]
    exact data.2 z hz
  have zero : count g r = 0 := by
    apply finsum_mem_eq_zero_of_forall_eq_zero
    intro z hz
    have ne : g z ≠ 0 := mul_ne_zero hs (clear _ (ball_subset_closedBall hz))
    simp [analyticOrderNatAt,analyticOrderAt_eq_zero.mpr (Or.inr ne)]
  have total := data.1
  rwa [ident,count_mul ha dg hr free,zero,add_zero] at total

end Matheron.DoubleTilt.Turn
