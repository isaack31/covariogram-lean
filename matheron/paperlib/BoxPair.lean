import PairedTest

/-! Two sections with a common base can be tested together, even
when neither of the tests has a positive sign on its own. -/
open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {J K : Set (X × Y)} {A B : Set Y} {u : X} {s d r e : Y} {g h : Y → ℝ}

/-- Integrate a lower bound with a bonus on a measurable part of the shell. -/
theorem shell_middle {T : Set Y} (k : IsCompact J) (kt : IsCompact T) (cg : Continuous g)
    {x : X} {r : Y} (sub : shifted T r ⊆ sliceAt J x)
    (zero : (∫ z in shifted T r, g (z+s)) = 0)
    {E : Set Y} (me : MeasurableSet E) {ε : ℝ}
    (low : ∀ z ∈ sliceAt J x \ shifted T r,
      E.indicator (fun _ => (1:ℝ)) z - ε ≤ g (z+s)) :
    volume.real ((sliceAt J x \ shifted T r) ∩ E) -
      ε * volume.real (sliceAt J x \ shifted T r) ≤ sectionTest J s g x := by
  have ks := sliceAt_compact k x
  have ms := (shifted_compact kt r).measurableSet
  have i : IntegrableOn (fun z => g (z+s)) (sliceAt J x) :=
    (cg.comp (continuous_id.add continuous_const)).continuousOn.integrableOn_compact ks
  have ic (c : ℝ) : IntegrableOn (fun _ : Y => c) (sliceAt J x \ shifted T r) :=
    integrableOn_const (measure_lt_top_mono sdiff_subset ks.measure_lt_top).ne
  have one : IntegrableOn (E.indicator (fun _ => (1:ℝ))) (sliceAt J x \ shifted T r) :=
    Integrable.indicator (ic 1) me
  have h := setIntegral_mono_on (one.sub (ic ε)) (i.mono_set sdiff_subset)
    (ks.measurableSet.diff ms) low
  simp only [Pi.sub_apply] at h
  rw [integral_sub one (ic ε),setIntegral_indicator me,setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul,mul_one,mul_comm _ ε,setIntegral_sdiff ms i sub,zero,sub_zero] at h
  exact h

private theorem section_pair_lower (base : Body (Prod.fst '' J))
    (same : Prod.fst '' K = Prod.fst '' J) (kj : IsCompact J) (kk : IsCompact K)
    (cg : Continuous g) (ch : Continuous h) (mass : detectable J A u)
    (low : ∃ c > (0:ℝ), ∃ a < base.support 0 u, ∀ x ∈ Prod.fst '' J, a < ⟪u,x⟫ →
      c * excessMass J A x ≤ sectionTest J s g x + sectionTest K r h x) :
    ∃ b > (0:ℝ), ∀ᶠ t in atTop,
      b ≤ t * (sectionMean J u s g t + sectionMean K u r h t) := by
  obtain ⟨c,hc,a,ha,near⟩ := low
  obtain ⟨b,hb,bd⟩ := mass
  have i := sectionTest_integrable kj s cg
  have j := sectionTest_integrable kk r ch
  rw [same] at j
  have est := tilted_lower_local base (excessMass_integrable kj A) (i.add j)
    ha hc hb near bd
  refine ⟨_,half_pos (mul_pos hc hb),?_⟩
  filter_upwards [est] with t ht
  have cw : Continuous (fun x : X => Real.exp ⟪t • u,x⟫) :=
    Real.continuous_exp.comp (innerSL ℝ (t • u)).continuous
  have iw := i.continuousOn_mul cw.continuousOn base.compact
  have jw := j.continuousOn_mul cw.continuousOn base.compact
  unfold sectionMean
  rw [same]
  unfold tiltedMean at ht ⊢
  simpa only [Pi.add_apply,mul_add,integral_add iw jw,add_div] using ht

/-- The two tests can have different functions, templates and shifts.
They use the same tilt and the same base. Only the first section
needs a quantitative lower bound for its excess mass. -/
theorem PairedTest.exclude_pair (p : PairedTest J A u s d g)
    (q : PairedTest K B u r e h) (base : Body (Prod.fst '' J))
    (same : Prod.fst '' K = Prod.fst '' J) (kj : IsCompact J) (kk : IsCompact K)
    (mp : detectable J A u) (mm : detectable J A (-u))
    (plus : ∃ c > (0:ℝ), ∃ a < base.support 0 u, ∀ x ∈ Prod.fst '' J, a < ⟪u,x⟫ →
      c * excessMass J A x ≤ sectionTest J s g x + sectionTest K r h x)
    (minus : ∃ c > (0:ℝ), ∃ a < base.support 0 (-u), ∀ x ∈ Prod.fst '' J, a < ⟪-u,x⟫ →
      c * excessMass J A x ≤ sectionTest J d g x + sectionTest K e h x) : False := by
  obtain ⟨a,ha,pa⟩ := section_pair_lower base same kj kk p.cont q.cont mp plus
  obtain ⟨b,hb,pb⟩ := section_pair_lower base same kj kk p.cont q.cont mm minus
  have lim := p.paired.add q.paired
  rw [add_zero] at lim
  apply (add_pos ha hb).not_ge
  apply ge_of_tendsto lim
  filter_upwards [pa,pb] with t ta tb
  exact (add_le_add ta tb).trans_eq (by ring)

end Matheron.Boundary
