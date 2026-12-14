import RealAxis
import RayEnvelope
import RealDiameter

open Filter Set Metric InnerProductSpace TauCeti MeasureTheory
open scoped Topology RealInnerProductSpace ComplexConjugate
noncomputable section
namespace Matheron.Liu

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ → ℕ}
    {f g : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ) → ℂ}
    {a b : C(EuclideanSpace ℝ (Fin n),ℝ)}
local notation "V" => EuclideanSpace ℝ (Fin n)

private theorem plane_harmonic (p q : ℝ) (D : Set ℂ) :
    HarmonicOnNhd (fun w : ℂ => q + w.re * p) D := by
  intro z _
  have h := (show AnalyticAt ℂ (fun w : ℂ => (q:ℂ) + w * (p:ℂ)) z by fun_prop).harmonicAt_re
  simpa only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero] using h

/-- On either side of the imaginary axis only an upper estimate is needed.
The second factor forces the correct boundary values on the real diameter. -/
theorem ray_upper (hK : Body K) (hk : StrictMono k)
    (af : AnalyticOnNhd ℂ f univ) (ag : AnalyticOnNhd ℂ g univ)
    (tf : FiniteType f) (tg : FiniteType g) (herm : ∀ v, f (bar v) = conj (f v))
    (prod : ∀ v, exponentialTransform K v = f v * g v)
    (fa : AxisGrowth f k a) (gb : AxisGrowth g k b) (sum : ∀ x, hK.support 0 x = a x + b x)
    (u : V) {z : ℂ} (hz : 0 < z.re) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 (z.re * a u)) ∧
      ∀ m, logMean (Scales.grid (k m)) f (z • axis u) ≤ r m := by
  obtain ⟨c,R,hR,mem,pos⟩ := positive_disk hz
  let D := ball (c : ℂ) R
  let S := closedBall (c : ℂ) R
  let d (w : ℂ) := w • axis u
  let s := Scales.grid ∘ k
  let q (j : ℕ) := (s j).avg (fun t => volume.real K / t)
  have esc := Scales.grid_escapes.comp hk
  have loss : Tendsto q atTop (𝓝 0) := esc.limit (tendsto_id.const_div_atTop _)
  have an : AnalyticOnNhd ℂ d univ := fun w _ => analyticAt_id.smul analyticAt_const
  have compact : IsCompact S := isCompact_closedBall _ _
  choose H hh ch eqh lh using fun m => logMean_majorant (s m) af an c R
  choose J hj cj eqj lj using fun m => logMean_majorant (s m) ag an c R
  obtain ⟨M,hM⟩ := tf.logMean_bound (compact.image (continuousOn_univ.mp an.continuousOn))
  have bound (m : ℕ) : ∀ w ∈ D, H m w ≤ M := by
    intro w hw
    refine (hh m).subharmonicOn.le_of_le_sphere (ch m)
      (harmonicOnNhd_const M) continuousOn_const ?_ _ (ball_subset_closedBall hw)
    intro x hx
    rw [eqh m hx]
    exact hM (k m) _ ⟨x,sphere_subset_closedBall hx,rfl⟩
  have joint : ∀ᶠ m in atTop, ∀ w ∈ S, H m w + J m w ≤ q m + w.re * hK.support 0 u := by
    filter_upwards [ray_majorization hK tf tg prod u compact (fun w hw => (pos w hw).le) esc] with m hm
    apply ((hh m).add (hj m)).subharmonicOn.le_of_le_sphere ((ch m).add (cj m))
      (plane_harmonic _ _ _) (continuous_const.add
        (Complex.continuous_re.mul continuous_const)).continuousOn
    intro w hw
    rw [Pi.add_apply,eqh m hw,eqj m hw]
    exact hm w (sphere_subset_closedBall hw)
  have real (x : ℝ) (hx : (x : ℂ) ∈ D) :
      Tendsto (fun m => H m x) atTop (𝓝 (x * a u)) := by
    have hx' : (x : ℂ) ∈ S := ball_subset_closedBall hx
    have xp : 0 < x := pos _ hx'
    have sm : d x = axis (x • u) := axis_scale x u
    obtain ⟨p,hp,bp⟩ := fa.lower hk (x • u)
    obtain ⟨r,hr,br⟩ := gb.lower hk (x • u)
    obtain ⟨_,_,a'⟩ := fa
    have scale := a'.scale x xp u
    rw [scale] at hp
    have top := (loss.add_const (x * hK.support 0 u)).sub hr
    have id : 0 + x * hK.support 0 u - b (x • u) = x * a u := by
      rw [zero_add,← hK.support_scale_pos xp,sum,add_sub_cancel_right,scale]
    rw [id] at top
    apply hp.squeeze' top
    · filter_upwards with m
      have l := lh m x hx'
      rw [sm] at l
      exact (bp m).trans l
    · filter_upwards [joint] with m h
      have j := lj m x hx'
      rw [sm] at j
      exact le_sub_iff_add_le.mpr ((add_le_add le_rfl ((br m).trans j)).trans (h _ hx'))
  have t := (diameter_limit hR hh bound real mem).div_const 2
  rw [show 2*z.re*a u/2 = z.re*a u by ring] at t
  refine ⟨_,t,fun m => ?_⟩
  have l := lh m z (ball_subset_closedBall mem)
  have r := lh m _ (ball_subset_closedBall (conj_mem_disk mem))
  unfold d at l r
  rw [logMean_conj herm] at r
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  rw [mul_two]
  exact add_le_add l r

end Matheron.Liu
