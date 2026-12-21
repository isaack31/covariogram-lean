import PolynomialLog
import RowWidth
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.CauchyIntegral

/-! A holomorphic logarithm at the endpoint of a zero-free polynomial
homotopy. The lift is normalized on the whole initial face. -/
open Set Filter Metric Polynomial
open scoped Topology Real
noncomputable section
namespace Matheron.Boundary

private theorem analytic_lift {f g : ℂ → ℂ} {z : ℂ} (cf : ContinuousAt f z)
    (dg : DifferentiableAt ℂ g z) (eq : ∀ᶠ w in 𝓝 z, Complex.exp (f w) = g w) :
    DifferentiableAt ℂ f z := by
  let a := Complex.exp (f z)
  have non : a ≠ 0 := Complex.exp_ne_zero _
  have one : g z / a = 1 := by rw [← eq.self_of_nhds]; exact div_self non
  have der := (dg.div_const a).clog (by rw [one]; exact Complex.one_mem_slitPlane)
  refine (der.add_const (f z)).congr_of_eventuallyEq ?_
  have h : Tendsto (fun w => (f w - f z).im) (𝓝 z) (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_im.continuousAt.tendsto.comp
      (cf.tendsto.sub_const (f z))
  filter_upwards [eq,h.eventually (Ioo_mem_nhds (neg_neg_of_pos Real.pi_pos) Real.pi_pos)]
    with w hw hw'
  change f w = Complex.log (g w / Complex.exp (f z)) + f z
  rw [← hw,← Complex.exp_sub,Complex.log_exp hw'.1 hw'.2.le,sub_add_cancel]

theorem disc_log {U : Set ℂ} (op : IsOpen U) (cv : Convex ℝ U) (ne : U.Nonempty)
    {F : ℝ → ℂ → ℂ} {d : ℕ}
    (ct : ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2) (Icc 0 1 ×ˢ U))
    (nz : ∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ U, F t z ≠ 0) (one : ∀ z ∈ U, F 0 z = 1)
    (pol : ∀ z ∈ U, ∃ p : ℂ[X], p.natDegree ≤ d ∧ ∀ t ∈ Icc (0:ℝ) 1, F t z = p.eval (t:ℂ))
    (an : ∀ z ∈ U, DifferentiableAt ℂ (F 1) z) :
    ∃ L : ℂ → ℂ, ∀ z ∈ U, DifferentiableAt ℂ L z ∧ Complex.exp (L z) = F 1 z ∧
      |(L z).im| ≤ (d+1:ℝ)*π := by
  let D := (univ : Set ℝ) ×ˢ U
  let r (t : ℝ) := max 0 (min 1 t)
  have range (t) : r t ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  let H (p : ℝ × ℂ) := F (r p.1) p.2
  have cvD : Convex ℝ D := convex_univ.prod cv
  have sc : IsSimplyConnected D := cvD.isSimplyConnected (univ_nonempty.prod ne)
  have o : IsOpen D := isOpen_univ.prod op
  have h : ContinuousOn H D := ct.comp
    (show Continuous (fun p : ℝ × ℂ => (r p.1,p.2)) by unfold r; fun_prop).continuousOn
    (fun p hp => ⟨range _,hp.2⟩)
  obtain ⟨G,cg,eg⟩ := Complex.exists_continuousOn_eqOn_exp_comp sc o h (by
    rintro ⟨p,hp,hz⟩
    exact nz _ (range _) p.2 hp.2 hz)
  let A (t : ℝ) (z : ℂ) := G (t,z) - G (0,z)
  have e (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (z : ℂ) (hz : z ∈ U) :
      Complex.exp (A t z) = F t z := by
    have g (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : Complex.exp (G (s,z)) = F s z := by
      change (Complex.exp ∘ G) (s,z) = _
      rw [eg (show (s,z) ∈ D from ⟨mem_univ _,hz⟩)]
      simp only [H,r,min_eq_right hs.2,max_eq_right hs.1]
    unfold A
    rw [Complex.exp_sub,g t ht,g 0 (left_mem_Icc.mpr zero_le_one),one _ hz,div_one]
  refine ⟨A 1,fun z hz => ?_⟩
  have endeq := e 1 (right_mem_Icc.mpr zero_le_one)
  have cont (t : ℝ) : ContinuousAt (fun w => G (t,w)) z :=
    (cg.continuousAt (o.mem_nhds (show (t,z) ∈ D from ⟨mem_univ _,hz⟩))).comp
      (by fun_prop : ContinuousAt (fun w => (t,w)) z)
  refine ⟨analytic_lift ((cont 1).sub (cont 0)) (an z hz)
    (show ∀ᶠ w in 𝓝 z, Complex.exp (A 1 w) = F 1 w from
      (show ∀ᶠ w in 𝓝 z, w ∈ U from op.mem_nhds hz).mono endeq),endeq z hz,?_⟩
  obtain ⟨p,deg,poly⟩ := pol z hz
  have c : Continuous (fun t => G (t,z)) := continuous_iff_continuousAt.mpr fun t =>
    (cg.continuousAt (o.mem_nhds (show (t,z) ∈ D from ⟨mem_univ _,hz⟩))).comp (f := fun s => (s,z)) (x := t)
      (by fun_prop)
  exact polynomial_log_angle (L := fun t => A t z) deg (c.sub continuous_const).continuousOn
    (sub_self _) (fun t ht => (e t ht z hz).trans (poly t ht))

end Matheron.Boundary
