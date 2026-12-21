import EpigraphCaps
import HalfChords

/-! Compact-window convergence uses the two ends of the actual chords.
The test function may depend on the index and on further parameters. -/
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Matheron.Contact
open Tangential

def RegionLimit (S : ℕ → Set (ℝ × ℝ)) (d : ChordSides) : Prop :=
  (∀ j, MeasurableSet (S j)) ∧ ∀ r > 0, ∃ l u : ℕ → ℝ,
    Tendsto l atTop (𝓝 (-d.left r)) ∧ Tendsto u atTop (𝓝 (d.right r)) ∧
    ∀ᶠ j in atTop, ∀ x : ℝ, (x,r) ∈ S j ↔ x ∈ Icc (l j) (u j)

private theorem stable_le {a : ℕ → ℝ} {u x : ℝ}
    (ha : Tendsto a atTop (𝓝 u)) (ne : x ≠ u) :
    ∀ᶠ n in atTop, (a n ≤ x ↔ u ≤ x) ∧ (x ≤ a n ↔ x ≤ u) := by
  rcases ne.lt_or_gt with h|h
  · filter_upwards [ha.eventually (lt_mem_nhds h)] with n hn
    exact ⟨iff_of_false (not_le_of_gt hn) (not_le_of_gt h), iff_of_true hn.le h.le⟩
  · filter_upwards [ha.eventually (gt_mem_nhds h)] with n hn
    exact ⟨iff_of_true hn.le h.le, iff_of_false (not_le_of_gt hn) (not_le_of_gt h)⟩

def mismatch (s t : Set (ℝ × ℝ)) (z : ℝ × ℝ) :=
  |s.indicator (fun _ => (1:ℝ)) z - t.indicator (fun _ => (1:ℝ)) z|

theorem mismatch_bound (s t : Set (ℝ × ℝ)) (z : ℝ × ℝ) : ‖mismatch s t z‖ ≤ 1 := by
  by_cases hs : z ∈ s <;> by_cases ht : z ∈ t <;> simp [mismatch,hs,ht]

theorem mismatch_measurable {s t : Set (ℝ × ℝ)} (ms : MeasurableSet s) (mt : MeasurableSet t) :
    Measurable (mismatch s t) :=
  continuous_abs.measurable.comp
    (((measurable_const (a := (1:ℝ))).indicator ms).sub (measurable_const.indicator mt))

theorem RegionLimit.mass {S : ℕ → Set (ℝ × ℝ)} {d : ChordSides}
    (h : RegionLimit S d) (M : ℝ) :
    Tendsto (fun j => ∫ z in box M, mismatch (S j) d.region z) atTop (𝓝 0) := by
  let e (j : ℕ) := mismatch (S j) d.region
  have me (j : ℕ) : Measurable (e j) := mismatch_measurable (h.1 j) d.measurable_region
  let P (z : ℝ × ℝ) := ∀ᶠ j in atTop, e j z = 0
  have mp : MeasurableSet {z | P z} := by
    rw [show {z | P z} = ⋃ N : ℕ, ⋂ j ≥ N, {z | e j z = 0} by
      ext z; simp [P,eventually_atTop]]
    exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_eq_fun (me j) measurable_const
  have ae : ∀ᵐ z ∂volume.restrict (box M), P z := by
    rw [box,Measure.volume_eq_prod,← Measure.prod_restrict]
    apply (Measure.ae_prod_iff_ae_ae (p := P) mp).mpr
    apply (Measure.ae_ae_comm (p := fun x r : ℝ => P (x,r)) mp).mpr
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (volume.ae_ne (0:ℝ))] with r hr ne
    have pr := lt_of_le_of_ne hr.1 ne.symm
    obtain ⟨l,u,hl,hu,eq⟩ := h.2 r pr
    filter_upwards [ae_restrict_of_ae (volume.ae_ne (-d.left r)),
      ae_restrict_of_ae (volume.ae_ne (d.right r))] with x xl xr
    unfold P
    filter_upwards [eq,stable_le hl xl,stable_le hu xr] with j hj left right
    have same : (x,r) ∈ S j ↔ (x,r) ∈ d.region := by
      change (x,r) ∈ S j ↔ x ∈ phaseCut d.domain d.graph r
      rw [hj x,d.cut pr]
      exact and_congr left.1 right.2
    by_cases hz : (x,r) ∈ d.region <;> simp [e,mismatch,same,hz]
  have hi : IntegrableOn (fun _ : ℝ × ℝ => (1:ℝ)) (box M) :=
    integrableOn_const (compact_box M).measure_lt_top.ne
  have lim : Tendsto (fun n => ∫ z in box M, e n z) atTop
      (𝓝 (∫ _z in box M, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun j => (me j).aestronglyMeasurable) hi
      (fun j => Eventually.of_forall (mismatch_bound _ _)) ?_
    filter_upwards [ae] with z hz
    exact tendsto_const_nhds.congr' (hz.mono fun _ q => q.symm)
  simpa only [integral_zero] using lim

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
namespace SideChart
variable {K : Set Plane} {n : Plane} {δ C : ℝ}

def rescale (A : SideChart K n δ C) (h l : ℝ) : Set (ℝ × ℝ) :=
  (fun z : ℝ × ℝ => (l*z.1,h*z.2)) ⁻¹' (A.chart.coords '' K)

theorem slice_rescale (A : SideChart K n δ C) (hK : Body K) {h l r : ℝ}
    (pl : 0 < l) (hr : h*r ∈ Ioc 0 δ) (x : ℝ) :
    (x,r) ∈ A.rescale h l ↔ x ∈ Icc (-(A.left (h*r)/l)) (A.right (h*r)/l) := by
  obtain ⟨_,_,a,b,bd,_⟩ := A.ends _ hr
  have v := A.chart.image_convex hK.convex
  change (l*x,h*r) ∈ A.chart.coords '' K ↔ -(_/l) ≤ x ∧ x ≤ _/l
  rw [← neg_div,div_le_iff₀ pl,le_div_iff₀ pl,mul_comm x l]
  refine ⟨bd _,fun hx => ?_⟩
  have path : Convex ℝ {y : ℝ | (y,h*r) ∈ A.chart.coords '' K} := by
    intro u hu w hw α β ha hb e
    have H := v hu hw ha hb e
    change (α*u + β*w,α*(h*r)+β*(h*r)) ∈ A.chart.coords '' K at H
    rwa [← add_mul,e,one_mul] at H
  exact path.ordConnected.out a b hx

theorem region_limit {n : ℕ → Plane} {h l : ℕ → ℝ} (hK : Body K) (pδ : 0 < δ)
    (A : ∀ j, SideChart K (n j) δ C)
    (ph : ∀ j, 0 < h j) (pl : ∀ j, 0 < l j) (small : Tendsto h atTop (𝓝 0))
    (d : ChordSides)
    (lim : ∀ r > 0,
      Tendsto (fun j => (A j).left (h j*r)/l j) atTop (𝓝 (d.left r)) ∧
      Tendsto (fun j => (A j).right (h j*r)/l j) atTop (𝓝 (d.right r))) :
    RegionLimit (fun j => (A j).rescale (h j) (l j)) d := by
  refine ⟨fun j => (hK.compact.image (A j).chart.continuous_coords).isClosed.measurableSet.preimage
    (by fun_prop),fun r pr => ?_⟩
  refine ⟨_,_,(lim r pr).1.neg,(lim r pr).2,?_⟩
  have e : Tendsto (fun j => h j*r) atTop (𝓝 0) := by simpa using small.mul_const r
  filter_upwards [e.eventually (gt_mem_nhds pδ)] with j hj
  exact (A j).slice_rescale hK (pl j) ⟨mul_pos (ph j) pr,le_of_lt hj⟩

end SideChart
end Matheron.Contact
