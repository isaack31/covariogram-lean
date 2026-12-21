import EndSlices
import InclinedEnvelope

/-! All cap conditions follow from a single rear section and the
width and growth bounds. The rate of damping is immaterial. -/
open Set MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace Matheron.Contact.Tangential

private theorem cap_volume {D : Set Chart} (k : IsCompact D) {x y M : ℝ} (le : x ≤ y)
    (side : ∀ z ∈ D, z.1 ∈ Icc x y)
    (bound : ∀ t ∈ Icc x y, volume.real (section5 D t) ≤ M) :
    volume.real D ≤ (y-x)*M := by
  have int : Integrable (D.indicator (1 : Chart → ℝ)) ((volume : Measure ℝ).prod volume) :=
    (integrable_indicator_iff k.measurableSet).mpr (integrableOn_const k.measure_lt_top.ne)
  have f (t : ℝ) : (∫ w : Five, D.indicator (1 : Chart → ℝ) (t,w)) =
      volume.real (section5 D t) := by
    rw [← integral_indicator_one (compact_section5 k t).measurableSet]
    rfl
  have small : ∀ t ∉ Icc x y, (∫ w : Five, D.indicator (1 : Chart → ℝ) (t,w)) = 0 := by
    intro t ht
    have e : section5 D t = ∅ := eq_empty_iff_forall_notMem.mpr fun w h => ht (side (t,w) h)
    rw [f,e,measureReal_empty]
  rw [← integral_indicator_one k.measurableSet,Measure.volume_eq_prod,integral_prod _ int,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero small]
  have c : IntegrableOn (fun _ : ℝ => M) (Icc x y) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  refine (setIntegral_mono_on int.integral_prod_left.integrableOn c measurableSet_Icc
    (fun t ht => (f t).trans_le (bound t ht))).trans_eq ?_
  rw [setIntegral_const,Real.volume_real_Icc_of_le le,smul_eq_mul]

structure PoleSections (A : ℕ → SlabChart) (W a : ℕ → ℝ) (q C L : ℝ) (G : ℕ → ℝ) : Prop where
  power : q < 1
  size : 0 ≤ C
  tall : Tendsto W atTop atTop
  valid : ∀ᶠ j in atTop, (A j).Valid (W j) q C L ∧ 0 ≤ a j ∧
    ∀ z ∈ (A j).body, z.1 ∈ Icc 0 (W j)
  rear : ∃ B ≥ (0:ℝ), ∀ᶠ j in atTop,
    volume.real (section5 (A j).body (W j-1)) ≤ B*|G j|

namespace PoleSections
variable {A : ℕ → SlabChart} {W a G : ℕ → ℝ} {q C L : ℝ}

/-- The earlier coordinate box criterion is sufficient. A volume
estimate also applies to axes whose transverse origin drifts. -/
theorem rear_of_box {B : ℝ} (pB : 0 ≤ B)
    (box : ∀ᶠ j in atTop, ∀ y ∈ section5 (A j).body (W j-1),
      |y 0| ≤ B*|G j| ∧ ∀ i : Fin 4, |y i.succ| ≤ B) :
    ∃ C ≥ (0:ℝ), ∀ᶠ j in atTop, volume.real (section5 (A j).body (W j-1)) ≤ C*|G j| := by
  refine ⟨2*B*(2*B)^4,by positivity,?_⟩
  filter_upwards [box] with j h
  exact (section_box (mul_nonneg pB (abs_nonneg _)) pB
    (fun y hy => (h y hy).1) (fun y hy => (h y hy).2)).trans_eq (by ring)

theorem rear_limit (s : PoleSections A W a q C L G) (hg : Tendsto G atTop (𝓝 0)) :
    Tendsto (fun j => volume.real (section5 (A j).body (W j-1))) atTop (𝓝 0) := by
  obtain ⟨B,_,bound⟩ := s.rear
  have sm := hg.abs.const_mul B
  rw [abs_zero,mul_zero] at sm
  exact squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) bound sm

private theorem damped_rear (s : PoleSections A W a q C L G) (T : ℝ)
    (hg : Tendsto G atTop (𝓝 0) ∨ Tendsto (fun j => a j*W j) atTop atTop) :
    Tendsto (fun j => damp (a j) (W j-T) *
      volume.real (section5 (A j).body (W j-1))) atTop (𝓝 0) := by
  have pos : ∀ᶠ j in atTop, 0 ≤ damp (a j) (W j-T) *
      volume.real (section5 (A j).body (W j-1)) :=
    Eventually.of_forall fun _ => mul_nonneg (exp_pos _).le measureReal_nonneg
  rcases hg with small | grows
  · refine squeeze_zero' pos ?_ (s.rear_limit small)
    filter_upwards [s.valid,s.tall.eventually (eventually_ge_atTop T)] with j h u
    exact mul_le_of_le_one_left measureReal_nonneg
      (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg h.2.1 (sub_nonneg.mpr u))))
  have high : Tendsto (fun j => a j*(W j-T)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (grows.const_mul_atTop (by norm_num : (0:ℝ) < 1/2))
    filter_upwards [s.valid,s.tall.eventually (eventually_ge_atTop (2*T))] with j h u
    change 1/2*(a j*W j) ≤ _
    rw [← mul_left_comm (a j) (1/2)]
    exact mul_le_mul_of_nonneg_left (by linarith) h.2.1
  have low := (Real.tendsto_exp_neg_atTop_nhds_zero.comp high).mul_const C
  rw [zero_mul] at low
  refine squeeze_zero' pos ?_ low
  filter_upwards [s.valid,s.tall.eventually (eventually_ge_atTop 2)] with j h u
  exact mul_le_mul_of_nonneg_left (SlabChart.at_one h.1 u).2 (exp_pos _).le

theorem caps (s : PoleSections A W a q C L G)
    (hg : Tendsto G atTop (𝓝 0) ∨ Tendsto (fun j => a j*W j) atTop atTop) :
    PoleCaps A W a q C L := by
  have wide := s.tall.eventually (eventually_ge_atTop (2:ℝ))
  refine ⟨s.power,s.size,s.tall,s.valid.mono fun _ h =>
    ⟨h.1,h.2.1,fun z hz => (h.2.2 z hz).1⟩,?_,?_⟩
  · intro T p
    refine ⟨(T-0)*((T+2)^5*C),?_⟩
    filter_upwards [s.valid,wide] with j h w
    have k : IsCompact ((A j).frontCap T) := h.1.compact.inter_right
      (isClosed_le continuous_fst continuous_const)
    apply cap_volume k p.le (fun z hz => ⟨(h.2.2 z hz.1).1,hz.2⟩)
    intro x hx
    refine (measureReal_mono (μ := volume) (show
      section5 ((A j).frontCap T) x ⊆ section5 (A j).body x from fun _ hy => hy.1)
      (compact_section5 h.1.compact x).measure_lt_top.ne).trans ?_
    exact (SlabChart.near_start h.1 w p.le hx).trans (mul_le_mul_of_nonneg_left
      (SlabChart.at_one h.1 w).1 (by positivity))
  intro T p
  have conv := ((s.damped_rear T hg).const_mul ((T+2)^5)).const_mul T
  rw [mul_zero,mul_zero] at conv
  refine squeeze_zero' (Eventually.of_forall fun _ =>
    mul_nonneg (exp_pos _).le measureReal_nonneg) ?_ conv
  filter_upwards [s.valid,wide] with j h w
  have k : IsCompact ((A j).backCap (W j) T) := h.1.compact.inter_right
    (isClosed_le continuous_const continuous_fst)
  have e : W j - (W j - T) = T := by ring
  rw [mul_left_comm ((T+2)^5) (damp _ _),mul_left_comm T (damp _ _)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  refine le_trans (cap_volume k (show W j - T ≤ W j by linarith)
    (fun z hz => ⟨hz.2,(h.2.2 z hz.1).2⟩) (M := (T+2)^5 *
      volume.real (section5 (A j).body (W j-1))) ?_) (by rw [e])
  intro x hx
  exact (measureReal_mono (μ := volume) (show
    section5 ((A j).backCap (W j) T) x ⊆ section5 (A j).body x from fun _ hy => hy.1)
    (compact_section5 h.1.compact x).measure_lt_top.ne).trans (SlabChart.near_end h.1 w p.le hx)

theorem weighted (s : PoleSections A W a q C L G) {b : ℝ} (pb : 0 < b) :
    ∃ B ≥ (0:ℝ), ∀ᶠ j in atTop, ∀ u > (0:ℝ), ‖(A j).weighted (b*u)‖ ≤ B*(1+u) := by
  have pc := s.size
  refine ⟨exp L * (3^5*C) * (1+b),by positivity,?_⟩
  filter_upwards [s.valid,s.tall.eventually (eventually_ge_atTop (2:ℝ))] with j h w u pu
  have bd := SlabChart.global_bound h.1 w s.size s.power (fun z hz => (h.2.2 z hz).2)
    (mul_pos pb pu).le
  have weight (y : Five) (hy : y ∈ section5 (A j).body (b*u)) :
      ‖complexWeight (A j).exponent (b*u,y)‖ ≤ exp L := by
    rw [complexWeight,norm_mul,Complex.norm_I,one_mul,Complex.norm_exp,exp_le_exp]
    exact (Complex.re_le_norm _).trans (h.1.bounded _ hy)
  refine (norm_setIntegral_le_of_norm_le_const
    (compact_section5 h.1.compact (b*u)).measure_lt_top weight).trans
    ((mul_le_mul_of_nonneg_left bd (exp_pos L).le).trans ?_)
  rw [← mul_assoc,mul_assoc _ (1+b)]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

end PoleSections
end Matheron.Contact.Tangential
