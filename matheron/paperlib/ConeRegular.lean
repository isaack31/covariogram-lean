import TangentExit

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.Caps
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}

variable [FiniteDimensional ℝ E]

/-- Compact families of regular contact pairs. The graph formulation
does not require extending the normal map across singular points. -/
structure Patch (hK : Body K) where
  graph : Set (E × E)
  compact : IsCompact graph
  inside : ∀ a ∈ graph, a.1 ∈ K
  unit : ∀ a ∈ graph, ‖a.2‖ = 1
  support : ∀ a ∈ graph, depth hK a.2 a.1 = 0
  regular : ∀ a ∈ graph, ∀ v, ‖v‖ = 1 → depth hK v a.1 = 0 → v = a.2

namespace Patch
variable {hK : Body K} (P : Patch hK)

theorem gap {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ P.graph, ∀ v : E, ‖v‖ = 1 →
      depth hK v a.1 < δ → ‖v - a.2‖ < ε := by
  let T := (P.graph ×ˢ sphere (0:E) 1) ∩ {z : (E × E) × E | ε ≤ ‖z.2 - z.1.2‖}
  have c : IsCompact T := (P.compact.prod (isCompact_sphere _ _)).inter_right
    (isClosed_le continuous_const (by fun_prop))
  have g : Continuous (fun z : (E × E) × E => depth hK z.2 z.1.1) :=
    ((hK.support 0).continuous.comp continuous_snd).sub
      (continuous_snd.inner (continuous_fst.comp continuous_fst))
  by_cases ne : T.Nonempty
  · obtain ⟨z,hz,low⟩ := c.exists_isMinOn ne g.continuousOn
    have d := depth_nonneg hK z.2 (P.inside z.1 hz.1.1)
    refine ⟨depth hK z.2 z.1.1,lt_of_le_of_ne d ?_,fun a ha v hv small => ?_⟩
    · intro eq
      have u := P.regular z.1 hz.1.1 _ (mem_sphere_zero_iff_norm.mp hz.1.2) eq.symm
      have f : ε ≤ ‖z.2 - z.1.2‖ := hz.2
      rw [u,sub_self,norm_zero] at f
      exact he.not_ge f
    · by_contra! h
      exact small.not_ge (low (show (a,v) ∈ T from ⟨⟨ha,mem_sphere_zero_iff_norm.mpr hv⟩,h⟩))
  · refine ⟨1,zero_lt_one,fun a ha v hv _ => ?_⟩
    by_contra! h
    exact ne ⟨(a,v),⟨ha,mem_sphere_zero_iff_norm.mpr hv⟩,h⟩

/-- Uniform entry in every bounded family with inward normal component
one. The only geometric assumption on the compact patch is regularity. -/
theorem enter (A : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a ∈ P.graph, ∀ w : E,
      ‖w‖ ≤ A → ⟪a.2,w⟫ = -1 → a.1 + t • w ∈ K := by
  let R := |A| + 1
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨δ,hd,close⟩ := P.gap (inv_pos.mpr hr)
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (div_pos hd hr))] with t ht small
  change 0 < t at ht
  intro a ha w hw e
  have bw := hw.trans ((le_abs_self A).trans (le_add_of_nonneg_right zero_le_one))
  refine Windows.mem_of_unit hK (fun v hv => ?_)
  have eq : depth hK v (a.1 + t • w) = depth hK v a.1 - t * ⟪v,w⟫ := by
    simp only [depth,inner_add_right,real_inner_smul_right]; ring
  rw [eq,sub_nonneg]
  by_cases h : depth hK v a.1 < δ
  · have l := (real_inner_le_norm (v-a.2) w).trans
      (mul_le_mul (close a ha v hv h).le bw (norm_nonneg w) (inv_pos.mpr hr).le)
    rw [inner_sub_left,e,inv_mul_cancel₀ hr.ne'] at l
    exact (mul_nonpos_of_nonneg_of_nonpos ht.le (by linarith : ⟪v,w⟫ ≤ 0)).trans
      (depth_nonneg hK v (P.inside a ha))
  · have l := real_inner_le_norm v w
    rw [hv,one_mul] at l
    exact (mul_le_mul_of_nonneg_left (l.trans bw) ht.le).trans
      (((lt_div_iff₀ hr).mp small).le.trans (le_of_not_gt h))

/-- The oblique projection of every sufficiently thin cap contains
each fixed multiple of its depth as a transverse disk. -/
theorem disk (A R : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a ∈ P.graph, ∀ b y : E, ‖b‖ ≤ R → ⟪a.2,b⟫ = 1 →
      ‖y‖ ≤ A → ⟪a.2,y⟫ = 0 → a.1 + t • (y-b) ∈ cap hK a.2 t := by
  filter_upwards [P.enter (A+R)] with t h
  intro a ha b y hb e hy tang
  have v : ⟪a.2,y-b⟫ = -1 := by rw [inner_sub_right,tang,e,zero_sub]
  refine ⟨h a ha _ ((norm_sub_le _ _).trans (add_le_add hy hb)) v, ?_⟩
  have m := P.support a ha
  unfold depth at m
  change depth hK a.2 (a.1 + t • (y-b)) ≤ t
  rw [depth,inner_add_right,real_inner_smul_right,v]
  linarith

end Patch
end Matheron.Caps
