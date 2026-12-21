import ProjectedExcess

/-! If a density takes its minimum throughout a supporting face,
compact superlevel sets suffice for convergence of its tilted average. -/
open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.Boundary
variable {Plane : Type} [NormedAddCommGroup Plane] [InnerProductSpace ℝ Plane]
    [FiniteDimensional ℝ Plane] [MeasurableSpace Plane] [BorelSpace Plane]
variable {D : Set Plane} {f : Plane → ℝ} {c : ℝ}

theorem tilted_mono_const (hD : Body D) (u : Plane) (i : IntegrableOn f D)
    (lo : ∀ x ∈ D, c ≤ f x) (t : ℝ) : c ≤ tiltedMean D u f t := by
  let w (x : Plane) := Real.exp ⟪t • u,x⟫
  have cw : Continuous w := Real.continuous_exp.comp (innerSL ℝ (t • u)).continuous
  have iw : IntegrableOn w D := cw.continuousOn.integrableOn_compact hD.compact
  rw [tiltedMean,le_div_iff₀ (hD.laplace_pos _),laplace,← integral_const_mul]
  refine setIntegral_mono_on (iw.const_mul c) (i.continuousOn_mul cw.continuousOn hD.compact)
    hD.compact.measurableSet ?_
  intro x hx
  rw [mul_comm c]
  exact mul_le_mul_of_nonneg_left (lo _ hx) (Real.exp_pos _).le

theorem tilted_face_limit (hD : Body D) (u : Plane) (i : IntegrableOn f D)
    (lo : ∀ x ∈ D, c ≤ f x) (closed : ∀ b > c, IsCompact {x | x ∈ D ∧ b ≤ f x})
    (face : ∀ x ∈ D, ⟪u,x⟫ = hD.support 0 u → f x ≤ c) :
    Tendsto (tiltedMean D u f) atTop (𝓝 c) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    exact Eventually.of_forall fun t => hr.trans_le (tilted_mono_const hD u i lo t)
  intro r hr
  obtain ⟨b,hb,br⟩ := exists_between hr
  obtain ⟨s,hs,low⟩ : ∃ s < hD.support 0 u, ∀ x ∈ D, b ≤ f x → ⟪u,x⟫ ≤ s := by
    by_cases ne : {x | x ∈ D ∧ b ≤ f x}.Nonempty
    · obtain ⟨x,hx,max⟩ := (closed b hb).exists_isMaxOn ne (innerSL ℝ u).continuous.continuousOn
      have le : ⟪u,x⟫ ≤ hD.support 0 u := by
        simpa [Body.support] using hD.le_support 0 u hx.1
      refine ⟨⟪u,x⟫,le.lt_of_ne (fun eq => hb.not_ge (hx.2.trans (face x hx.1 eq))),?_⟩
      exact fun y hy l => max ⟨hy,l⟩
    · exact ⟨_,sub_lt_self _ zero_lt_one,fun x hx l => (ne ⟨x,hx,l⟩).elim⟩
  obtain ⟨v,sv,vh⟩ := exists_between hs
  obtain ⟨a,ha,lb⟩ := hD.laplace_lower u v vh
  let g (x : Plane) := f x - c
  have ig : IntegrableOn g D := i.sub (integrableOn_const hD.compact.measure_lt_top.ne)
  let C := ∫ x in D, g x
  have lim := (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr sv))).mul_const C
  rw [zero_mul] at lim
  filter_upwards [lim.eventually (gt_mem_nhds (mul_pos (sub_pos.mpr br) ha)),
    eventually_ge_atTop (0:ℝ)] with t small ht
  change Real.exp ((s-v)*t) * C < (r-b)*a at small
  have err : Real.exp (t*s) * C < (r-b) * laplace D (t • u) := by
    rw [show (s-v)*t = t*s-t*v by ring,Real.exp_sub,div_mul_eq_mul_div,
      div_lt_iff₀ (Real.exp_pos _),mul_assoc] at small
    exact small.trans_le (mul_le_mul_of_nonneg_left (lb t ht) (sub_nonneg.mpr br.le))
  let w (x : Plane) := Real.exp ⟪t • u,x⟫
  have cw : Continuous w := Real.continuous_exp.comp (innerSL ℝ (t • u)).continuous
  have iw : IntegrableOn w D := cw.continuousOn.integrableOn_compact hD.compact
  have bound : (∫ x in D, w x * f x) ≤ b * laplace D (t • u) + Real.exp (t*s)*C := by
    change _ ≤ b * (∫ x in D, w x) + Real.exp (t*s) * ∫ x in D, g x
    rw [← integral_const_mul,← integral_const_mul,← integral_add (iw.const_mul b)
      (ig.const_mul (Real.exp (t*s)))]
    refine setIntegral_mono_on (i.continuousOn_mul cw.continuousOn hD.compact)
      ((iw.const_mul b).add (ig.const_mul (Real.exp (t*s)))) hD.compact.measurableSet ?_
    intro x hx
    have wp : 0 ≤ w x := (Real.exp_pos _).le
    have gp : 0 ≤ g x := sub_nonneg.mpr (lo _ hx)
    change w x * f x ≤ b * w x + Real.exp (t*s) * g x
    by_cases h : b ≤ f x
    · have cmp : w x ≤ Real.exp (t*s) := by
        unfold w
        rw [real_inner_smul_left]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (low x hx h) ht)
      refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right cmp gp))
      unfold g
      linarith only [mul_le_mul_of_nonneg_left hb.le wp]
    · rw [mul_comm b]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (le_of_not_ge h) wp)
        (mul_nonneg (Real.exp_pos _).le gp)
  rw [tiltedMean,div_lt_iff₀ (hD.laplace_pos _)]
  exact bound.trans_lt (by linarith only [err])

end Matheron.Boundary
