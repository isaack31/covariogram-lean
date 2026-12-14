import ClusterCount

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate BigOperators
noncomputable section
namespace Matheron.Liu

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}
local notation "V" => E →L[ℝ] ℂ

/-- Local data on one bounded disc for the two transforms. All
requirements concern an arbitrarily small neighbourhood of x. -/
structure Fits (K L : Set E) (m : V → ℂ → ℕ) (R : ℝ) (x : V) : Prop where
  chart : ChartAt m x R
  le : ∀ a, ‖a‖ ≤ R → m x a ≤ mult (ray K x) a
  maximal : ∃ f : V → ℂ, AnalyticAt ℂ f x ∧ (∃ᶠ y in 𝓝 x, f y ≠ 0) ∧
    ∀ᶠ y in 𝓝 x, f y ≠ 0 → ∀ a, ‖a‖ ≤ R → m y a = common (ray K y) (ray L y) a

def LocalCommonModels (K L : Set E) : Prop :=
  ∀ x : V, ∀ R : ℝ, 0 < R → ∃ m : V → ℂ → ℕ, ∀ᶠ y in 𝓝 x, Fits K L m R y

variable {m n : (E →L[ℝ] ℂ) → ℂ → ℕ} {R T : ℝ} {x : E →L[ℝ] ℂ}

theorem Fits.overlap (h : Fits K L m R x) (q : ∀ᶠ y in 𝓝 x, Fits K L n T y)
    {a : ℂ} (ha : ‖a‖ < R) (ht : ‖a‖ < T) : m x a = n x a := by
  obtain ⟨r,⟨⟨hr,hs⟩,cr⟩,cs⟩ := ((((eventually_mem_set.mpr (Ioo_mem_nhdsGT (sub_pos.mpr ha))).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT (sub_pos.mpr ht)))).and (h.chart.count ha)).and
    (q.self_of_nhds.chart.count ht)).exists
  obtain ⟨f,an,ne,ok⟩ := h.maximal
  obtain ⟨y,fy,ny,ay,ey,c₁,c₂⟩ := (ne.and_eventually (q.and (an.eventually_analyticAt.and
    (eventually_eventually_nhds.mpr ok |>.and ((eventually_eventually_nhds.mpr cr).and
      (eventually_eventually_nhds.mpr cs)))))).exists
  obtain ⟨g,_,ng,eg⟩ := ny.maximal
  obtain ⟨z,gz,fz,em,en,cm,cn⟩ := (ng.and_eventually
    ((ay.continuousAt.eventually_ne fy).and (ey.and (eg.and (c₁.and c₂))))).exists
  have E : (m x a : ℝ) = n x a := by
    rw [← cm, ← cn, discCount_congr hr.2 (em fz), discCount_congr hs.2 (en gz)]
  exact_mod_cast E

/-- Glue independently chosen models. At each parameter and each root
we read the multiplicity in a chart reaching strictly beyond that root.
The overlap lemma then recovers any prescribed bounded portion locally. -/
theorem LocalCommonModels.glue (h : LocalCommonModels K L) : CommonClusters K L := by
  choose M hM using h
  let μ : V → ℂ → ℕ := fun v a => M v (‖a‖ + 1) (by positivity) v a
  have cmp (v : V) (r : ℝ) (hr : 0 < r) :
      ∀ᶠ y in 𝓝 v, ∀ a, ‖a‖ < r → μ y a = M v r hr y a := by
    filter_upwards [eventually_eventually_nhds.mpr (hM v r hr)] with y hy
    intro a ha
    exact (hM y (‖a‖+1) (by positivity)).self_of_nhds.overlap hy (by linarith) ha
  refine ⟨μ, fun v a => (hM v (‖a‖+1) (by positivity)).self_of_nhds.le a (by linarith),
    ?_, ?_⟩
  · intro v r hr
    have pr : 0 < r + 1 := by linarith
    obtain ⟨l,d,C,eq⟩ := (hM v (r+1) pr).self_of_nhds.chart
    refine ⟨l,d,C,?_⟩
    filter_upwards [eq,cmp v _ pr] with y ey cy
    intro φ bd
    refine Eq.trans ?_ (ey φ (fun a ha => bd a (by linarith)))
    apply tsum_congr
    intro a
    by_cases q : ‖a‖ ≤ r
    · rw [cy a (by linarith)]
    · simp [bd a (not_le.mp q)]
  · intro n v
    have pr : 0 < (n:ℝ) + 1 + 1 := by positivity
    obtain ⟨f,an,ne,ok⟩ := (hM v _ pr).self_of_nhds.maximal
    refine ⟨f,an,ne,?_⟩
    filter_upwards [ok,cmp v _ pr] with y oy cy
    intro ny a ha
    exact (cy a (by linarith)).trans (oy ny a (by linarith))

theorem LocalCommonModels.factorization (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (h : LocalCommonModels K L) :
    ∃ A B, Factorization K L A B :=
  h.glue.factorization hK hL eq

end Matheron.Liu
