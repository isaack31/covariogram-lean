import RegularMoments

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate BigOperators
noncomputable section
namespace Matheron.Liu

open Complex
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "V" => E →L[ℝ] ℂ


private theorem disc_zero {F : ℂ → ℂ} (a : AnalyticOnNhd ℂ F (ball (0:ℂ) 2))
    (h : ∀ t : ℝ, ‖t‖ < 2 → F t = 0) : F I = 0 := by
  have zero : ∀ᶠ t : ℝ in 𝓝[≠] 0, F t = 0 := by
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ) < 2))] with t ht
    exact h t (by simpa using ht)
  have map : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] ((0:ℝ):ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t ht => by simpa using ht)
  rw [ofReal_zero] at map
  exact a.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball (0:ℂ) 2).isPreconnected (mem_ball_self (by norm_num))
    (map.frequently zero.frequently) (show I ∈ ball (0:ℂ) 2 by simp)

private def lineDisc (y : V) (z : ℂ) := y + ((1 + I*z)/2) • (bar y - y)

private theorem lineDisc_real (y : V) (t : ℝ) : bar (lineDisc y t) = lineDisc y t := by
  apply ContinuousLinearMap.ext
  intro u
  change conj (y u + ((1 + I*t)/2) * (conj (y u) - y u)) =
    y u + ((1 + I*t)/2) * (conj (y u) - y u)
  simp only [map_add, map_mul, map_sub, map_div₀, map_one, map_ofNat, conj_I, conj_ofReal, conj_conj]
  ring

private theorem lineDisc_cont : Continuous (Function.uncurry (lineDisc (E := E))) :=
  continuous_fst.add ((continuous_const.add
    (continuous_const.mul continuous_snd)).div_const _ |>.smul
    ((bar_continuous.comp continuous_fst).sub continuous_fst))

/-- A holomorphic germ vanishing on the real slice vanishes as a complex
germ. The affine disc through y and its conjugate has a real diameter. -/
theorem real_slice_identity {x : V} (hx : bar x = x) {f : V → ℂ}
    (hf : AnalyticAt ℂ f x) (hz : ∀ᶠ u in 𝓝 x, bar u = u → f u = 0) :
    ∀ᶠ y in 𝓝 x, f y = 0 := by
  obtain ⟨U,hu,ho,hm⟩ := _root_.mem_nhds_iff.mp (hf.eventually_analyticAt.and hz)
  have sub : ({x} : Set V) ×ˢ closedBall (0:ℂ) 2 ⊆ Function.uncurry (lineDisc (E := E)) ⁻¹' U := by
    rintro ⟨y,z⟩ ⟨(rfl : y = x), _⟩
    simpa [lineDisc, Function.uncurry, hx] using hm
  obtain ⟨A,B,ha,_,ax,bb,h⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) (ho.preimage lineDisc_cont) sub
  filter_upwards [ha.mem_nhds (ax (mem_singleton x))] with y hy
  have mem (z : ℂ) (hz : z ∈ ball (0:ℂ) 2) : lineDisc y z ∈ U :=
    @h (y,z) ⟨hy,bb (ball_subset_closedBall hz)⟩
  have a : AnalyticOnNhd ℂ (f ∘ lineDisc y) (ball (0:ℂ) 2) :=
    fun z hz => (hu (mem z hz)).1.comp (show AnalyticAt ℂ (lineDisc y) z by unfold lineDisc; fun_prop)
  have e := disc_zero a fun t ht => (hu (mem t (by simpa using ht))).2 (lineDisc_real y t)
  change f (lineDisc y I) = 0 at e
  have q : lineDisc y I = y := by
    unfold lineDisc
    rw [I_mul_I, add_neg_cancel, zero_div]
    ext1 u
    change y u + (0:ℂ) * (bar y u - y u) = y u
    ring
  rwa [q] at e

end Matheron.Liu
