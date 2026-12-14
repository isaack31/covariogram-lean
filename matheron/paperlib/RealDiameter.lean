import HarmonicComparison
import TauCeti.Analysis.Complex.Conformal.Vitali

open Filter Set Metric InnerProductSpace TauCeti
open scoped Topology ComplexConjugate
noncomputable section
namespace Matheron.Liu

theorem conj_mem_disk {c R : ℝ} {z : ℂ} (hz : z ∈ ball (c : ℂ) R) :
    conj z ∈ ball (c : ℂ) R := by
  rw [mem_ball,← Complex.conj_ofReal c,Complex.dist_conj_conj]
  exact hz

private theorem center_acc {c R : ℝ} (hr : 0 < R) :
    AccPt (c : ℂ) (𝓟 (ball (c : ℂ) R ∩ range Complex.ofReal)) := by
  have t : Tendsto Complex.ofReal (𝓝[≠] c) (𝓝[≠] (c : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.tendsto c).mono_left
      nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun e => hx (Complex.ofReal_injective e)
  apply accPt_iff_frequently_nhdsNE.mpr
  apply t.frequently
  apply Eventually.frequently
  filter_upwards [(tendsto_nhdsWithin_iff.mp t).1.eventually (ball_mem_nhds _ hr)] with x hx
  exact ⟨hx,x,rfl⟩

/-- Bounded-above harmonic majorants on a real-centred disk. The symmetric
part of the limit is forced by its values on the real diameter. -/
theorem diameter_limit {H : ℕ → ℂ → ℝ} {c R a M : ℝ} (hr : 0 < R)
    (hh : ∀ n, HarmonicOnNhd (H n) (ball (c : ℂ) R))
    (bound : ∀ n, ∀ z ∈ ball (c : ℂ) R, H n z ≤ M)
    (real : ∀ x : ℝ, (x : ℂ) ∈ ball (c : ℂ) R →
      Tendsto (fun n => H n x) atTop (𝓝 (x*a))) {z : ℂ} (hz : z ∈ ball (c : ℂ) R) :
    Tendsto (fun n => H n z + H n (conj z)) atTop (𝓝 (2 * z.re * a)) := by
  let D := ball (c : ℂ) R
  let A := D ∩ range Complex.ofReal
  choose h ha he using fun n => (hh n).exists_analyticOnNhd_ball_re_eq
  let F (n : ℕ) (w : ℂ) := Complex.exp (h n w + conj (h n (conj w)))
  let g (w : ℂ) := Complex.exp (2 * w * (a:ℂ))
  have an (n : ℕ) : DifferentiableOn ℂ (F n) D := by
    intro w hw
    have d := (ha n _ (conj_mem_disk hw)).conj_conj
    rw [Complex.conj_conj] at d
    exact ((ha n w hw).add d).cexp.differentiableAt.differentiableWithinAt
  have norm (n : ℕ) (w : ℂ) (hw : w ∈ D) :
      ‖F n w‖ = Real.exp (H n w + H n (conj w)) := by
    unfold F
    rw [Complex.norm_exp,Complex.add_re,Complex.conj_re]
    exact congrArg Real.exp (congrArg₂ (· + ·) (he n hw) (he n (conj_mem_disk hw)))
  have hb : IsLocallyBoundedOn F D := by
    apply isLocallyBoundedOn_of_forall_norm_le (C := Real.exp (M+M))
    intro n w hw
    rw [norm n w hw]
    exact Real.exp_le_exp.mpr (add_le_add (bound n _ hw) (bound n _ (conj_mem_disk hw)))
  have pts (w : ℂ) (hw : w ∈ A) : Tendsto (fun n => F n w) atTop (𝓝 (g w)) := by
    obtain ⟨hw,x,rfl⟩ := hw
    have t := (Complex.continuous_ofReal.tendsto _).comp
      ((real x hw).const_mul 2).rexp
    apply Tendsto.congr' _ (show Tendsto (fun n => (Real.exp (2 * H n x) : ℂ))
        atTop (𝓝 (g x)) by
      simpa only [g,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_ofNat,
        mul_assoc,Function.comp_def] using t)
    filter_upwards with n
    change (↑(Real.exp (2 * H n x)) : ℂ) =
      Complex.exp (h n x + conj (h n (conj (x : ℂ))))
    rw [Complex.conj_ofReal,Complex.add_conj,Complex.ofReal_exp,← he n hw]
  have pc : IsPreconnected D := (convex_ball _ _).isPreconnected
  have hc : (c : ℂ) ∈ D := mem_ball_self hr
  obtain ⟨q,hq,eq,t⟩ := vitali_of_tendsto isOpen_ball pc an hb
    inter_subset_left hc (center_acc hr) pts
  have ag : AnalyticOnNhd ℂ g D := by
    intro w _
    exact (show AnalyticAt ℂ (fun u : ℂ => 2 * u * (a:ℂ)) w by fun_prop).cexp
  have id := (hq.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    ag pc hc ((accPt_iff_frequently_nhdsNE.mp (center_acc hr)).mono fun _ e => eq e)
  have lim := (t.tendsto_at hz).norm
  rw [id hz] at lim
  unfold g at lim
  rw [Complex.norm_exp] at lim
  have hlim := lim.log (Real.exp_pos _).ne'
  simp only [norm _ z hz,Real.log_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.re_ofNat,Complex.im_ofNat,zero_mul,mul_zero,sub_zero] at hlim
  exact hlim

end Matheron.Liu
