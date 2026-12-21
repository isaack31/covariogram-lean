import ChordConcavity
import Mathlib.Analysis.Convex.Continuous

/-! Extract an ordinary subsequence on every positive depth at once.
Diagonal selection on a countable dense set determines every cluster
point, since the eventual concavity inequalities pass to the limit. -/
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "E" => EuclideanSpace ℝ (Fin 2)

open Filter
open scoped Topology

private def extendProfile (L : Ioi (0 : ℝ) → ℝ) (x : ℝ) : ℝ :=
  if h : 0 < x then L ⟨x,h⟩ else 0

theorem concave_subsequence {f : ℕ → ℝ → ℝ} {M : ℝ → ℝ}
    (bound : ∀ i, ∀ x : ℝ, 0 < x → f i x ∈ Icc 0 (M x))
    (conc : ∀ x : ℝ, 0 < x → ∀ y : ℝ, 0 < y → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 →
      ∀ᶠ i in atTop, a * f i x + b * f i y ≤ f i (a*x + b*y)) :
    ∃ (φ : ℕ → ℕ) (L : ℝ → ℝ), StrictMono φ ∧ ConcaveOn ℝ (Ioi 0) L ∧
      ∀ x : ℝ, 0 < x → L x ∈ Icc 0 (M x) ∧ Tendsto (fun i => f (φ i) x) atTop (𝓝 (L x)) := by
  let I := Ioi (0:ℝ)
  let F (i : ℕ) (x : I) := f i x
  obtain ⟨D,count,dense⟩ := TopologicalSpace.exists_countable_dense I
  let : Countable D := count.to_subtype
  let G (i : ℕ) (x : D) := F i x.val
  have kd : IsCompact {g : D → ℝ | ∀ d, g d ∈ Icc 0 (M d.val.val)} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  obtain ⟨g,_,φ,mono,lim⟩ := kd.tendsto_subseq (x := G) (fun i d => bound i _ d.val.property)
  let S := {v : I → ℝ | ∀ x, v x ∈ Icc 0 (M x.val)}
  have ks : IsCompact S := isCompact_pi_infinite (fun _ => isCompact_Icc)
  have mem : ∀ᶠ i in atTop, (F ∘ φ) i ∈ S :=
    Eventually.of_forall fun i x => bound _ _ x.property
  have prop (v : I → ℝ) (hit : MapClusterPt v atTop (F ∘ φ)) :
      ConcaveOn ℝ I (extendProfile v) ∧ ∀ d : D, v d.val = g d := by
    obtain ⟨U,sub,t⟩ := mapClusterPt_iff_ultrafilter.mp hit
    have conv (x : ℝ) (px : 0 < x) :
        Tendsto (fun i => f (φ i) x) (U : Filter ℕ) (𝓝 (extendProfile v x)) := by
      rw [extendProfile,dite_eq_left px]
      exact tendsto_pi_nhds.mp t ⟨x,px⟩
    constructor
    · refine ⟨convex_Ioi _,?_⟩
      intro x hx y hy a b ha hb eq
      have pos : 0 < a*x + b*y := convex_Ioi (𝕜 := ℝ) _ hx hy ha hb eq
      simp only [smul_eq_mul]
      exact le_of_tendsto_of_tendsto (((conv x hx).const_mul a).add ((conv y hy).const_mul b))
        (conv _ pos) ((mono.tendsto_atTop.eventually (conc x hx y hy a b ha hb eq)).filter_mono sub)
    · intro d
      exact tendsto_nhds_unique (tendsto_pi_nhds.mp t d.val)
        ((tendsto_pi_nhds.mp lim d).mono_left sub)
  obtain ⟨v,hv,hit⟩ := ks.exists_mapClusterPt_of_frequently mem.frequently
  have cont (w : I → ℝ) (hw : MapClusterPt w atTop (F ∘ φ)) : Continuous w := by
    have eq : I.domRestrict (extendProfile w) = w := by
      funext x
      exact dite_eq_left x.property
    rw [← eq,← continuousOn_iff_continuous_domRestrict]
    exact (prop w hw).1.continuousOn isOpen_Ioi
  have all : Tendsto (F ∘ φ) atTop (𝓝 v) := by
    apply ks.tendsto_nhds_of_unique_mapClusterPt mem
    intro w _ hw
    apply Continuous.ext_on dense (cont w hw) (cont v hit)
    intro x hx
    exact ((prop w hw).2 ⟨x,hx⟩).trans ((prop v hit).2 ⟨x,hx⟩).symm
  refine ⟨φ,extendProfile v,mono,(prop v hit).1,fun x px => ?_⟩
  rw [extendProfile,dite_eq_left px]
  exact ⟨hv ⟨x,px⟩,tendsto_pi_nhds.mp all ⟨x,px⟩⟩

theorem profile_monotone {L : ℝ → ℝ} (conc : ConcaveOn ℝ (Ioi 0) L)
    (pos : ∀ u > 0, 0 ≤ L u) : MonotoneOn L (Ioi 0) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with e | lt
  · exact e ▸ le_rfl
  by_contra! drop
  let t := L y * (y-x) / (L x-L y)
  have dp := sub_pos.mpr drop
  have yp : 0 < y := hy
  have tp : 0 ≤ t := div_nonneg (mul_nonneg (pos y yp) (sub_nonneg.mpr lt.le)) dp.le
  let z := y+t+1
  have yz : y < z := by unfold z; linarith
  have zp := yp.trans yz
  have sec := conc.slope_anti_adjacent hx (show z ∈ Ioi (0:ℝ) from zp) lt yz
  rw [div_le_div_iff₀ (sub_pos.mpr yz) (sub_pos.mpr lt)] at sec
  have big : L y * (y-x) < (z-y)*(L x-L y) := by
    apply (div_lt_iff₀ dp).mp
    change t < z-y
    unfold z
    linarith
  linarith only [sec,big,mul_nonneg (pos z zp) (sub_nonneg.mpr lt.le)]

end Matheron.Contact
