import ConvexLayers
import ChordExtraction

/-! Recover the convex graph from the two half lengths of the limiting
chords. Depth zero may carry a plateau. All data are at positive depths. -/
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact

structure ChordSides where
  left : ℝ → ℝ
  right : ℝ → ℝ
  lc : ConcaveOn ℝ (Ioi 0) left
  rc : ConcaveOn ℝ (Ioi 0) right
  ln : ∀ t > 0, 0 ≤ left t
  rn : ∀ t > 0, 0 ≤ right t

namespace ChordSides
variable (d : ChordSides) {x y t : ℝ}

def interval (t : ℝ) := Icc (-d.left t) (d.right t)
def depths (x : ℝ) := {t | 0 < t ∧ x ∈ d.interval t}
def domain := {x | (d.depths x).Nonempty}
def graph (x : ℝ) := sInf (d.depths x)

theorem nonneg (x : ℝ) : 0 ≤ d.graph x :=
  Real.le_sInf (fun _ h => h.1.le) le_rfl

theorem at_depth (ht : 0 < t) (hx : x ∈ d.interval t) :
    x ∈ d.domain ∧ d.graph x ≤ t :=
  ⟨⟨t,ht,hx⟩,csInf_le (show BddBelow (d.depths x) from ⟨0,fun _ h => h.1.le⟩) ⟨ht,hx⟩⟩

private theorem below (hx : x ∈ d.domain) (ht : d.graph x < t) : x ∈ d.interval t := by
  obtain ⟨s,⟨ps,hs⟩,st⟩ := exists_lt_of_csInf_lt (show (d.depths x).Nonempty from hx) ht
  have pt := ps.trans st
  exact ⟨(neg_le_neg (profile_monotone d.lc d.ln ps pt st.le)).trans hs.1,
    hs.2.trans (profile_monotone d.rc d.rn ps pt st.le)⟩

theorem cut (ht : 0 < t) : phaseCut d.domain d.graph t = d.interval t := by
  ext u
  refine ⟨fun h => ?_,d.at_depth ht⟩
  have ev : ∀ᶠ s in 𝓝[>] t, u ∈ d.interval s :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun _ hs => d.below h.1 (h.2.trans_lt hs)
  have lim {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioi 0) f) : Tendsto f (𝓝[>] t) (𝓝 (f t)) :=
    ((hf.continuousOn isOpen_Ioi).continuousAt (Ioi_mem_nhds ht)).tendsto.mono_left
      nhdsWithin_le_nhds
  exact ⟨le_of_tendsto (lim d.lc).neg (ev.mono fun _ h => h.1),
    ge_of_tendsto (lim d.rc) (ev.mono fun _ h => h.2)⟩

theorem length (ht : 0 < t) :
    phaseLength d.domain d.graph t = d.left t + d.right t := by
  have le : -d.left t ≤ d.right t := (neg_nonpos.mpr (d.ln t ht)).trans (d.rn t ht)
  rw [phaseLength,d.cut ht,interval,Real.volume_real_Icc_of_le le,sub_neg_eq_add,add_comm]

private theorem mix (hx : x ∈ d.domain) (hy : y ∈ d.domain) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a+b = 1) (ε : ℝ) (pe : 0 < ε) :
    a*x+b*y ∈ d.domain ∧ d.graph (a*x+b*y) ≤ a*d.graph x+b*d.graph y+ε := by
  let s := d.graph x+ε
  let u := d.graph y+ε
  have ps : 0 < s := add_pos_of_nonneg_of_pos (d.nonneg _) pe
  have pu : 0 < u := add_pos_of_nonneg_of_pos (d.nonneg _) pe
  have xs : x ∈ d.interval s := d.below hx (lt_add_of_pos_right _ pe)
  have yu : y ∈ d.interval u := d.below hy (lt_add_of_pos_right _ pe)
  have eq : a*s+b*u = a*d.graph x+b*d.graph y+ε := by
    unfold s u
    linear_combination ε * sum
  rw [← eq]
  have dep : 0 < a*s+b*u := by
    rw [eq]
    exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg ha (d.nonneg x)) (mul_nonneg hb (d.nonneg y))) pe
  apply d.at_depth dep
  have l : a*d.left s + b*d.left u ≤ d.left (a*s+b*u) := d.lc.2 ps pu ha hb sum
  have r : a*d.right s + b*d.right u ≤ d.right (a*s+b*u) := d.rc.2 ps pu ha hb sum
  refine ⟨(neg_le_neg l).trans ?_,(add_le_add (mul_le_mul_of_nonneg_left xs.2 ha)
    (mul_le_mul_of_nonneg_left yu.2 hb)).trans r⟩
  rw [neg_add,← mul_neg,← mul_neg]
  exact add_le_add (mul_le_mul_of_nonneg_left xs.1 ha) (mul_le_mul_of_nonneg_left yu.1 hb)

theorem convex : ConvexOn ℝ d.domain d.graph := by
  constructor
  · intro x hx y hy a b ha hb eq
    exact (d.mix hx hy ha hb eq 1 zero_lt_one).1
  intro x hx y hy a b ha hb eq
  exact le_of_forall_pos_le_add (fun ε p => (d.mix hx hy ha hb eq ε p).2)

theorem measurable : Measurable d.graph := by
  apply measurable_of_Ici
  intro r
  rcases le_or_gt r 0 with hr | hr
  · rw [show d.graph ⁻¹' Ici r = univ from eq_univ_of_forall (fun u => hr.trans (d.nonneg u))]
    exact MeasurableSet.univ
  have eq : d.graph ⁻¹' Ici r = d.domain \ {u ∈ d.domain | d.graph u < r} := by
    ext u
    by_cases hu : u ∈ d.domain
    · simp [hu]
    have out : d.graph u = 0 := by
      rw [graph,not_nonempty_iff_eq_empty.mp (show ¬ (d.depths u).Nonempty from hu),
        Real.sInf_empty]
    simp [hu,out,hr.not_ge]
  rw [eq]
  exact d.convex.1.ordConnected.measurableSet.diff (d.convex.convex_lt r).ordConnected.measurableSet

theorem minimum : 0 ∈ d.domain ∧ d.graph 0 = 0 := by
  have h (s : ℝ) (ps : 0 < s) := d.at_depth (x := 0) ps
    ⟨neg_nonpos.mpr (d.ln s ps),d.rn s ps⟩
  refine ⟨(h 1 zero_lt_one).1,le_antisymm ?_ (d.nonneg _)⟩
  exact le_of_forall_pos_le_add (fun ε p => by simpa using (h ε p).2)

theorem bounded {M u : ℝ} (bd : ∀ s > 0, d.left s+d.right s ≤ M) (hu : u ∈ Ioc (0:ℝ) 1)
    (bend : u*(d.left 1+d.right 1) < d.left u+d.right u) :
    BoundedPhase d.domain d.graph := by
  refine ⟨d.convex.1.ordConnected.measurableSet,?_,d.measurable,d.convex,fun x _ => d.nonneg x,
    ⟨0,d.minimum⟩,fun t ht => by rw [d.cut ht]; exact isClosed_Icc,⟨u,hu,?_⟩⟩
  · apply (isCompact_Icc (a := -M) (b := M)).isBounded.subset
    rintro x ⟨s,ps,hx⟩
    exact ⟨by linarith [hx.1,bd s ps,d.rn s ps],by linarith [hx.2,bd s ps,d.ln s ps]⟩
  rw [d.length zero_lt_one,d.length hu.1]
  exact bend

end ChordSides
end Matheron.Contact
