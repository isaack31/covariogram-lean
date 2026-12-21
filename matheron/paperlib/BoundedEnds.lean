import BoundedOscillation
import ConvexLayers

/-! No independent oscillation hypothesis for a bounded phase domain.
One nontrivial tangential segment suffices, even if it contains zeros. -/
open Set Filter MeasureTheory Matheron.Liu
open scoped FourierTransform ComplexConjugate Topology
noncomputable section
namespace Matheron.Contact
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P Q R S : Set E}
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {K L : Set X}
open scoped unitInterval

/-- The two-end data from an equal-covariogram pair cannot occur for
a bounded convex phase with a strict bend and distinct positive scales. -/
theorem bounded_end_obstruction {J : Set ℝ} {φ : ℝ → ℝ} {a r : ℝ} {ρ : ℂ}
    (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (hP : Body P) (hQ : Body Q) (hS : Body S)
    (h : BoundedPhase J φ) (ha : 0 < a) (small : a < 1)
    (rows : ∀ᶠ ξ in 𝓝 (0:E), verticalRows P Q R S ρ
      (profileWave J φ 1 0) (profileWave J φ a 0) ξ)
    {N : NormalSweep K E ρ}
    (samples : ∀ᶠ ξ in 𝓝 (0:E), sampleRows N L P Q R S
      (profileWave J φ 1 0) (profileWave J φ a 0) ξ)
    (hr : 0 < r)
    (tangent : tangentRows P Q R S ρ (profileWave J φ 1) (profileWave J φ a) r) :
    False := by
  let A := profileWave J φ 1
  let B := profileWave J φ a
  have cmp := (vertical_spectrum hK hL eq hP hQ hS h.top_nonzero rows samples).1
  have ca : Continuous A :=
    continuousOn_univ.mp (profile_analytic h.domain h.bound h.measurable 1).continuousOn
  have cb : Continuous B :=
    continuousOn_univ.mp (profile_analytic h.domain h.bound h.measurable a).continuousOn
  have op : IsOpen (nonzeroArc A B) :=
    ((isOpen_ne_fun ca continuous_const).inter
      (isOpen_ne_fun cb continuous_const)).connectedComponentIn
  have mem : (0:ℝ) ∈ nonzeroArc A B :=
    mem_connectedComponentIn ⟨h.top_nonzero,second_end_ne hP h.top_nonzero rows⟩
  obtain ⟨δ,hd,sub⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds mem)
  let d := min δ r
  have pos : 0 < d := lt_min hd hr
  apply small.ne'
  apply local_scale_unique (t := d/2) h.domain h.bound h.positive h.measurable zero_lt_one ha
  filter_upwards [Ioo_mem_nhds (half_pos pos) (half_lt_self pos)] with t ht
  have low := ht.1
  have high := lt_min_iff.mp ht.2
  have arc : t ∈ nonzeroArc A B :=
    sub (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos low]; exact high.1)
  apply tangent_modulus hP hQ hS ca cb h.top_nonzero cmp arc
  let v : I := ⟨t/r,div_nonneg low.le hr.le,(div_le_one hr).mpr high.2.le⟩
  have e : (v:ℝ)*r = t := div_mul_cancel₀ _ hr.ne'
  simpa only [e] using tangent.shorten v

end Matheron.Contact
