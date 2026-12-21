import PhaseShell

/-! Cancellation at opposite contacts already forces vanishing on
the template. The translated sections have minimum volume there. -/
open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
variable {J : Set (X × Y)} {T : Set Y} {u : X} {s d : Y} {w : Y →L[ℝ] ℂ}

private theorem cap_lower {D : Set X} (base : Body D) {f : X → ℝ} (hi : IntegrableOn f D)
    {c : ℝ} (hc : 0 < c)
    (face : ∀ x ∈ D, ⟪u,x⟫ = base.support 0 u → ContinuousWithinAt f D x ∧ f x = c) :
    ∀ᶠ t : ℝ in atTop, c/2*1/2 ≤ t * tiltedMean D u f t := by
  let B := {x | x ∈ D ∧ f x ≤ c/2}
  have sub : closure B ⊆ D := closure_minimal (fun _ h => h.1) base.compact.isClosed
  have k := base.compact.of_isClosed_subset isClosed_closure sub
  have gap (x) (hx : x ∈ closure B) : ⟪u,x⟫ < base.support 0 u := by
    have le := base.le_support 0 u (sub hx)
    rw [sub_zero] at le
    refine le.lt_of_ne fun eq => ?_
    obtain ⟨cf,ex⟩ := face x (sub hx) eq
    obtain ⟨δ,pδ,near⟩ := Metric.continuousWithinAt_iff.mp cf (c/2) (half_pos hc)
    obtain ⟨y,hy,hdist⟩ := Metric.mem_closure_iff.mp hx δ pδ
    have h := near hy.1 ((dist_comm y x).trans_lt hdist)
    rw [Real.dist_eq,ex,abs_lt] at h
    linarith only [h.1,hy.2]
  obtain ⟨a,ha,low⟩ : ∃ a < base.support 0 u, ∀ x ∈ D, a < ⟪u,x⟫ → c/2*1 ≤ f x := by
    by_cases ne : (closure B).Nonempty
    · obtain ⟨x,hx,maxi⟩ := k.exists_isMaxOn ne (innerSL ℝ u).continuous.continuousOn
      refine ⟨_,gap x hx,fun y hy high => ?_⟩
      rw [mul_one]
      exact le_of_not_gt fun h => high.not_ge (maxi (subset_closure (show y ∈ B from ⟨hy,h.le⟩)))
    refine ⟨_,sub_lt_self _ zero_lt_one,fun y hy _ => ?_⟩
    rw [mul_one]
    exact le_of_not_gt fun h => ne ⟨y,subset_closure ⟨hy,h.le⟩⟩
  have one : IntegrableOn (fun _ : X => (1:ℝ)) D := integrableOn_const base.compact.measure_lt_top.ne
  refine tilted_lower_local base one hi ha (half_pos hc) zero_lt_one low ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  simp only [tiltedMean,mul_one]
  change 1 ≤ t * (laplace D (t • u) / laplace D (t • u))
  rwa [div_self (base.laplace_pos _).ne',mul_one]

private theorem cap_limit {D : Set X} (base : Body D) {f : X → ℝ} (hi : IntegrableOn f D)
    {c : ℝ} (face : ∀ x ∈ D, ⟪u,x⟫ = base.support 0 u → ContinuousWithinAt f D x ∧ f x = c) :
    Tendsto (tiltedMean D u f) atTop (𝓝 c) := by
  have above {g : X → ℝ} (i : IntegrableOn g D) {b : ℝ} (hb : 0 < b)
      (hg : ∀ x ∈ D, ⟪u,x⟫ = base.support 0 u → ContinuousWithinAt g D x ∧ g x = b) :
      ∀ᶠ t : ℝ in atTop, 0 < tiltedMean D u g t := by
    filter_upwards [cap_lower base i hb hg,eventually_ge_atTop (0:ℝ)] with t h ht
    exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h) ht
  have ic (r : ℝ) : IntegrableOn (fun _ : X => r) D :=
    integrableOn_const base.compact.measure_lt_top.ne
  have sub {g h : X → ℝ} (i : IntegrableOn g D) (j : IntegrableOn h D) (t : ℝ) :
      tiltedMean D u (g-h) t = tiltedMean D u g t - tiltedMean D u h t := by
    have cw : Continuous (fun x : X => Real.exp ⟪t • u,x⟫) :=
      Real.continuous_exp.comp (innerSL ℝ (t • u)).continuous
    simp only [tiltedMean,Pi.sub_apply,mul_sub,integral_sub
      (i.continuousOn_mul cw.continuousOn base.compact)
      (j.continuousOn_mul cw.continuousOn base.compact),sub_div]
  have const (r t : ℝ) : tiltedMean D u (fun _ => r) t = r := by
    rw [tiltedMean,integral_mul_const,mul_comm]
    exact mul_div_cancel_right₀ _ (base.laplace_pos _).ne'
  apply tendsto_order.mpr
  constructor
  · intro r hr
    have p := above (hi.sub (ic r)) (sub_pos.mpr hr) fun x hx ex =>
      ⟨(face x hx ex).1.sub continuousWithinAt_const,congrArg (· - r) (face x hx ex).2⟩
    filter_upwards [p] with t ht
    rwa [sub hi (ic r),const,sub_pos] at ht
  intro r hr
  have p := above ((ic r).sub hi) (sub_pos.mpr hr) fun x hx ex =>
    ⟨continuousWithinAt_const.sub (face x hx ex).1,congrArg (r - ·) (face x hx ex).2⟩
  filter_upwards [p] with t ht
  rwa [sub (ic r) hi,const,sub_pos] at ht

theorem tightFace.phase_limit (face : tightFace J T u s)
    (base : Body (Prod.fst '' J)) (k : IsCompact J) (kt : IsCompact T) (all : fits J T)
    (w : Y →L[ℝ] ℂ) :
    Tendsto (phaseMean J u s w) atTop (𝓝 (∫ z in T, Complex.exp (w z))) := by
  have part (L : ℂ →L[ℝ] ℝ) :
      Tendsto (fun t => L (phaseMean J u s w t)) atTop (𝓝 (L (∫ z in T, Complex.exp (w z)))) := by
    simp_rw [phaseMean_part k]
    have cg : Continuous (fun z => L (Complex.exp (w z))) := L.continuous.comp w.continuous.cexp
    apply cap_limit base (sectionTest_integrable k s cg)
    intro x hx ex
    have eq := face x hx ex
    have low (y) (hy : y ∈ Prod.fst '' J) : volume.real (sliceAt J x) ≤ volume.real (sliceAt J y) := by
      obtain ⟨r,sub⟩ := all y hy
      rw [eq,shifted_volume,← shifted_volume T r]
      exact measureReal_mono sub (sliceAt_compact k y).measure_lt_top.ne
    have c : Continuous (fun z => Complex.exp (w (z+s))) :=
      (w.continuous.comp (continuous_id.add continuous_const)).cexp
    refine ⟨Matheron.Contact.sec4_integral_min k x low (L.continuous.comp c),?_⟩
    rw [sectionTest,eq,L.integral_comp_comm (c.continuousOn.integrableOn_compact
      (shifted_compact kt s)),shifted_integral kt,sub_self,map_zero,Complex.exp_zero,mul_one]
  have p := Complex.continuous_ofReal.continuousAt.tendsto.comp (part Complex.reCLM)
  have m := Complex.continuous_ofReal.continuousAt.tendsto.comp (part Complex.imCLM)
  simpa only [Function.comp_def,Complex.reCLM_apply,Complex.imCLM_apply,Complex.re_add_im]
    using p.add (m.mul_const Complex.I)

theorem phaseCancels.template_zero (h : phaseCancels J u s d w)
    (base : Body (Prod.fst '' J)) (k : IsCompact J) (kt : IsCompact T) (all : fits J T)
    (plus : tightFace J T u s) (minus : tightFace J T (-u) d) :
    (∫ z in T, Complex.exp (w z)) = 0 := by
  have lim := (plus.phase_limit base k kt all w).add (minus.phase_limit base k kt all w)
  have inv : Tendsto (fun t : ℝ => (t:ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
  have zero := inv.mul h
  rw [zero_mul] at zero
  have eq := tendsto_nhds_unique lim (zero.congr' (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr ht.ne') _))
  rwa [← two_mul,mul_eq_zero,or_iff_right (by norm_num : (2:ℂ) ≠ 0)] at eq

theorem phaseCancels.integral_zero (cancels : phaseCancels J u s d w)
    (base : Body (Prod.fst '' J)) (k : IsCompact J) (kt : IsCompact T) (all : fits J T)
    (plus : tightFace J T u s) (minus : tightFace J T (-u) d)
    {μ : Measure ↥(frontier T)} [IsProbabilityMeasure μ]
    (law : ∀ g, PairedTest J T u s d g → (∫ z, g z ∂μ) = 0) :
    (∫ z, Complex.exp (w z) ∂μ) = 0 := by
  let : CompactSpace ↥(frontier T) :=
    isCompact_iff_compactSpace.mp (kt.of_isClosed_subset isClosed_frontier kt.isClosed.frontier_subset)
  have zero := cancels.template_zero base k kt all plus minus
  have part (L : ℂ →L[ℝ] ℝ) : L (∫ z, Complex.exp (w z) ∂μ) = 0 := by
    have cg : Continuous (fun z : ↥(frontier T) => Complex.exp (w z)) :=
      (w.continuous.comp continuous_subtype_val).cexp
    rw [← L.integral_comp_comm (cg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    exact law _ (cancels.test k kt zero L)
  exact Complex.ext (part Complex.reCLM) (part Complex.imCLM)

/-- Simultaneous vanishing for the full, possibly uncountable set of
frequencies satisfying pointwise first-order cancellation. -/
theorem phase_law (base : Body (Prod.fst '' J)) (k : IsCompact J)
    (kt : IsCompact T) (nt : T.Nonempty) (all : fits J T)
    (plus : tightFace J T u s) (minus : tightFace J T (-u) d)
    (mp : detectable J T u) (mm : detectable J T (-u)) :
    ∃ μ : Measure ↥(frontier T), IsProbabilityMeasure μ ∧ ∀ w : Y →L[ℝ] ℂ,
      phaseCancels J u s d w →
        (∫ z, Complex.exp (w z) ∂μ) = 0 := by
  obtain ⟨μ,prob,law⟩ := shell_law base k kt nt all plus minus mp mm
  exact ⟨μ,prob,fun _ h => h.integral_zero base k kt all plus minus law⟩

end Matheron.Boundary
