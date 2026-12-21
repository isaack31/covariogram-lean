import FaceLift
import TangentAxis
import MeanFrame

/-! A single real shift separates the high zeros of the two physical
transforms. The opposite tilts are essential since the second transform
is evaluated at the negative of the argument of the first one. -/
open Set MeasureTheory Filter
open scoped ENNReal Pointwise Topology
noncomputable section
namespace Matheron.Contact.Facet
local notation "Y" => EuclideanSpace ℝ (Fin 5)
open Module Matheron.Liu
open scoped RealInnerProductSpace
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "Frame" => (E ≃L[ℝ] (ℝ × Y))
local notation "Form" => (E →ₗ[ℝ] ℝ)
variable {l r : Form} {e : Frame} {K L P Q : Set E} {x y p u v : E}

theorem dual (f : Form) : ∃ w : E, ∀ z, ⟪w,z⟫ = f z :=
  ⟨(InnerProductSpace.toDual ℝ E).symm f.toContinuousLinearMap,
    fun _ => InnerProductSpace.toDual_symm_apply⟩

private theorem large_common (hK : Body K) (u w : E)
    (inf : {z : ℂ | TangentZero K L (Liu.axis w + z • Liu.axis u)}.Infinite) :
    ∃ z : ℕ → ℂ, Tendsto (fun j => ‖z j‖) atTop atTop ∧
      ∀ j, TangentZero K L (Liu.axis w + z j • Liu.axis u) := by
  let f (z : ℂ) := exponentialTransform K (Liu.axis w + z • Liu.axis u)
  have an : AnalyticOnNhd ℂ f univ := by
    intro z _
    have path : AnalyticAt ℂ (fun c : ℂ => Liu.axis w + c • Liu.axis u) z :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    exact (transform_entire hK _ (mem_univ _)).comp path
  have nz : f 0 ≠ 0 := by
    have e : (0 : ℂ) • Liu.axis u = 0 := by ext1 a; exact zero_mul _
    unfold f
    rw [e,add_zero,real_normalizer]
    exact Complex.ofReal_ne_zero.mpr (hK.laplace_pos _).ne'
  have co := an.preimage_zero_mem_codiscrete nz
  have far (j : ℕ) : ∃ z : ℂ, (j:ℝ) < ‖z‖ ∧
      TangentZero K L (Liu.axis w + z • Liu.axis u) := by
    by_contra! h
    have fin := (isCompact_closedBall (0:ℂ) (j:ℝ)).finite_sdiff_of_mem_codiscreteWithin
      (codiscreteWithin_mono (subset_univ _) co)
    apply inf
    refine fin.subset fun z hz => ⟨?_,fun a => a hz.1⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt (fun e => h z e hz)
  choose z high hits using far
  exact ⟨z,tendsto_atTop_mono (fun j => (high j).le) tendsto_natCast_atTop_atTop,hits⟩

theorem Side.line (s : Side P l r p x y) (hK : Body K) (hL : Body L)
    (sum : K = P+Q) (diff : L = P-Q)
    (ker : ∀ z, l z = 0 ∧ r z = 0 ↔ z ∈ directions Q)
    (hu : ∀ z, ⟪u,z⟫ = l z) : LineTest K L u := by
  obtain ⟨v,hv⟩ := dual r
  have first := s.excludes hK sum ker hu hv
  rw [sub_eq_add_neg] at diff
  have second := s.reverse.excludes hL diff (by simpa only [Mean.dir_neg,LinearMap.neg_apply,
    neg_eq_zero] using ker) hu (v := -v) (by intro a; rw [inner_neg_left,hv]; rfl)
  obtain ⟨t,a,b⟩ := (first.and second).exists
  refine .inl ⟨t • v,?_⟩
  by_contra inf
  obtain ⟨w,freq,hits⟩ := large_common hK _ _ inf
  by_cases h : ∃ᶠ j in atTop, 0 ≤ (w j).re
  · obtain ⟨k,hk,hz⟩ := frequently_iff_seq_forall.mp h
    exact a (w ∘ k) hz (freq.comp hk) (fun j => (hits (k j)).1)
  obtain ⟨k,hk,hz⟩ := frequently_iff_seq_forall.mp (not_frequently.mp h).frequently
  refine b (fun j => -(w (k j))) ?_ ?_ ?_
  · intro j
    rw [Complex.neg_re,neg_nonneg]
    exact (lt_of_not_ge (hz j)).le
  · simpa only [norm_neg,Function.comp_def] using freq.comp hk
  intro j
  rw [smul_neg,map_neg,
    show -(w (k j)) • Liu.axis u = -(w (k j) • Liu.axis u) by ext1 a; exact neg_mul _ _,
    ← neg_add]
  exact (hits (k j)).2.1

end Matheron.Contact.Facet
