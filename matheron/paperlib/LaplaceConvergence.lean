import PlanarLimits
import LaplaceProfiles

/-! Compact sections have upper semicontinuous diameters, even at
empty levels. Inside the half-plane the moving chord transforms pass
to the limit by a single integrable majorant. -/
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "E" => EuclideanSpace ℝ (Fin 2)

open Filter
open scoped Topology

private theorem endpoints {X : Type*} [MetricSpace X] {S : Set X} (k : IsCompact S)
    {a : ℝ} (pa : 0 < a) (h : a ≤ diam S) : ∃ x ∈ S, ∃ y ∈ S, a ≤ dist x y := by
  have ne : S.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,diam_empty] at h
    exact pa.not_ge h
  obtain ⟨p,hp,mx⟩ := (k.prod k).exists_isMaxOn (ne.prod ne)
    (continuous_fst.dist continuous_snd).continuousOn
  refine ⟨p.1,hp.1,p.2,hp.2,h.trans (diam_le_of_forall_dist_le dist_nonneg ?_)⟩
  intro x hx y hy
  exact mx (show (x,y) ∈ S ×ˢ S from ⟨hx,hy⟩)

theorem chord_semicontinuous {K : Set E} (k : IsCompact K) (n : E) :
    UpperSemicontinuous (chordDiameter K n) := by
  let d (y : E) := supportValue K 0 n - ⟪n,y⟫
  have ct : Continuous d := by unfold d; fun_prop
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro a
  rcases le_or_gt a 0 with na | pa
  · have eq : chordDiameter K n ⁻¹' Ici a = univ :=
      eq_univ_of_forall fun _ => na.trans diam_nonneg
    rw [eq]
    exact isClosed_univ
  let S := (K ×ˢ K) ∩ {p : E × E | d p.1 = d p.2 ∧ a ≤ dist p.1 p.2}
  have compact : IsCompact S := (k.prod k).inter_right
    ((isClosed_eq (ct.comp continuous_fst) (ct.comp continuous_snd)).inter
      (isClosed_le continuous_const (continuous_fst.dist continuous_snd)))
  have eq : chordDiameter K n ⁻¹' Ici a = (fun p : E × E => d p.1) '' S := by
    ext t
    let T := {y ∈ K | d y = t}
    have kt : IsCompact T := k.inter_right (isClosed_eq ct continuous_const)
    constructor
    · intro h
      change a ≤ diam T at h
      obtain ⟨x,⟨hx,dx⟩,y,⟨hy,dy⟩,far⟩ := endpoints kt pa h
      exact ⟨(x,y),⟨⟨hx,hy⟩,dx.trans dy.symm,far⟩,dx⟩
    · rintro ⟨p,⟨⟨x,y⟩,e,far⟩,et⟩
      change a ≤ diam T
      exact far.trans (dist_le_diam_of_mem kt.isBounded (show p.1 ∈ T from ⟨x,et⟩)
        (show p.2 ∈ T from ⟨y,e.symm.trans et⟩))
  rw [eq]
  exact (compact.image (ct.comp continuous_fst)).isClosed

private theorem envelope_linear {C t : ℝ} (pC : 0 ≤ C) (pt : 0 ≤ t) :
    chordEnvelope C t ≤ C*(1+t) := by
  apply mul_le_mul_of_nonneg_left _ pC
  refine max_le (by linarith) ?_
  rcases le_total t 1 with h | h
  · exact (Real.rpow_le_one pt h (by norm_num : (0:ℝ) ≤ 8/9)).trans (by linarith)
  · exact (Real.rpow_le_self_of_one_le h (by norm_num : (8:ℝ)/9 ≤ 1)).trans (by linarith)

theorem laplace_convergence {C : ℝ} {F : ℕ → ℝ → ℝ} {L : ℝ → ℝ}
    (pC : 0 < C) (meas : ∀ i, Measurable (F i))
    (bound : ∀ i, ∀ t : ℝ, 0 < t → F i t ∈ Icc 0 (chordEnvelope C t))
    (lim : ∀ t : ℝ, 0 < t → Tendsto (fun i => F i t) atTop (𝓝 (L t)))
    {w : ℕ → ℂ} {z : ℂ} (freq : Tendsto w atTop (𝓝 z)) (hr : 0 < z.re) :
    Tendsto (fun i => normalizedLaplace (F i) (w i)) atTop (𝓝 (normalizedLaplace L z)) := by
  let v : ℂ := z/2
  have pv : 0 < v.re := by simp [v,hr]
  have lt : v.re < z.re := by simp [v]; linarith
  have late : ∀ᶠ i in atTop, v.re < (w i).re :=
    (Complex.continuous_re.continuousAt.tendsto.comp freq).eventually (lt_mem_nhds lt)
  have int : IntegrableOn (fun t : ℝ => C*(‖decay v t‖ + ‖(t:ℂ)*decay v t‖)) (Ioi 0) :=
    ((decay_integrable pv).norm.add (laplace_linear pv).1.norm).const_mul C
  apply (freq.pow 2).mul
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ int
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t pt
    have d : Continuous (fun q : ℂ => decay q t) := by unfold decay; fun_prop
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (lim t pt)).mul
      (d.continuousAt.tendsto.comp freq)
  · exact Eventually.of_forall fun i =>
      ((Complex.continuous_ofReal.measurable.comp (meas i)).mul
        (show Continuous (decay (w i)) by unfold decay; fun_prop).measurable).aestronglyMeasurable
  · filter_upwards [late] with i hi
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t pt
    have p : 0 < t := pt
    have d : ‖decay (w i) t‖ ≤ ‖decay v t‖ := by
      simp only [decay,Complex.norm_exp,Real.exp_le_exp,Complex.mul_re,Complex.neg_re,
        Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      exact mul_le_mul_of_nonneg_right (neg_le_neg hi.le) p.le
    have h := bound i t p
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.1,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
    exact (mul_le_mul (h.2.trans (envelope_linear pC.le p.le)) d
      (norm_nonneg _) (by positivity)).trans_eq (by ring)

end Matheron.Contact
