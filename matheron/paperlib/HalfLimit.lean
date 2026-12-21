import ProfileGraph

/-! Squeezing a rescaled half chord by two nearby dilations.
The bounds need only hold eventually for each fixed dilation. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact

theorem half_limit {f : ℝ → ℝ} (conc : ConcaveOn ℝ (Ioi 0) f)
    {A B : ℝ → ℝ} {a : ℝ} (pa : 0 < a) {h l : ℕ → ℝ}
    (ph : ∀ j, 0 < h j) (pl : ∀ j, 0 < l j) (zero : Tendsto h atTop (𝓝 0))
    (lim : ∀ u > 0, Tendsto (fun j => A (h j*u)/l j) atTop (𝓝 (f u)))
    (lo : ∀ b ∈ Ioo (0:ℝ) a, ∀ᶠ s in 𝓝[>] (0:ℝ), b * A s ≤ B (b*s))
    (hi : ∀ b > a, ∀ᶠ s in 𝓝[>] (0:ℝ), B (b*s) ≤ b * A s)
    (u : ℝ) (pu : 0 < u) :
    Tendsto (fun j => B (a*h j*u)/(a*l j)) atTop (𝓝 (f u)) := by
  let G (b : ℝ) := b/a * f (a*u/b)
  have cont : ContinuousAt G a := by
    have interior : 0 < a*u/a := by positivity
    have c := (conc.continuousOn isOpen_Ioi).continuousAt (Ioi_mem_nhds interior)
    exact (continuousAt_id.div_const a).mul
      (c.comp (continuousAt_const.div continuousAt_id pa.ne'))
  have value : G a = f u := by simp [G,pa.ne']
  have approx (b : ℝ) (pb : 0 < b) :
      Tendsto (fun j => b * A (h j*(a*u/b))/(a*l j)) atTop (𝓝 (G b)) ∧
      Tendsto (fun j => h j*(a*u/b)) atTop (𝓝[>] (0:ℝ)) ∧
      ∀ j, b*(h j*(a*u/b)) = a*h j*u := by
    refine ⟨((lim (a*u/b) (by positivity)).const_mul (b/a)).congr (fun j => ?_),?_,fun j => ?_⟩
    · rw [div_mul_div_comm]
    · refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun j => mul_pos (ph j) (div_pos (mul_pos pa pu) pb)⟩
      simpa using zero.mul_const (a*u/b)
    · field_simp
  apply tendsto_order.mpr
  constructor
  · intro x hx
    rw [← value] at hx
    obtain ⟨b,hb,gt⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT pa)).and
      ((cont.eventually (lt_mem_nhds hx)).filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨limit,t,eq⟩ := approx b hb.1
    filter_upwards [limit.eventually (lt_mem_nhds gt),t.eventually (lo b hb)] with j l h
    rw [eq j] at h
    exact lt_of_lt_of_le l (div_le_div_of_nonneg_right h (mul_pos pa (pl j)).le)
  · intro x hx
    rw [← value] at hx
    obtain ⟨b,hb,lt⟩ := ((eventually_mem_set.mpr (self_mem_nhdsWithin : Set.Ioi a ∈ 𝓝[>] a)).and
      ((cont.eventually (gt_mem_nhds hx)).filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨limit,t,eq⟩ := approx b (lt_trans pa hb)
    filter_upwards [limit.eventually (gt_mem_nhds lt),t.eventually (hi b hb)] with j l h
    rw [eq j] at h
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right h (mul_pos pa (pl j)).le) l

end Matheron.Contact
