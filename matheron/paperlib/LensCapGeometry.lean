import FaceAxes
import CapSlide

open Set Filter MeasureTheory
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

variable {D S : Set Base} {r : Base → ℝ}

variable {n τ : RealTest} {a b p q x y : Base}

/-- Displace the lower face strictly inside the upper one. All nearby
overlaps are caps of the first copy. The cut height depends only on
the normal component of the displacement. -/
theorem cap_near (k : IsCompact D) (cv : Convex ℝ D)
    (axes : ∀ u v, n u = n v → τ u = τ v → u = v)
    (ha : a ∈ contacts D n) (hb : b ∈ contacts D n)
    (hp : p ∈ contacts D (-n)) (low : n p < n a)
    {v : Base} (height : n v = n p - n a)
    (strict : ∀ z ∈ contacts D (-n), τ (z-v) ∈ Ioo (τ a) (τ b)) :
    ∀ᶠ u in 𝓝 v, lens D u = {z ∈ D | n z ≤ n a + n u} := by
  have cap : ∀ᶠ u in 𝓝 v, ∀ z ∈ D, n (z-u) ≤ n a → z-u ∈ D := by
    apply k.eventually_forall_of_forall_eventually
    intro z hz
    have d : Tendsto (fun w : Base × Base => w.2-w.1) (𝓝 (v,z)) (𝓝 (z-v)) :=
      (continuous_snd.sub continuous_fst).tendsto _
    have lo : n p ≤ n z := by simpa using hp.2 z hz
    rcases lo.eq_or_lt with e|g
    · have h : z ∈ contacts D (-n) := by
        refine ⟨hz,fun t ht => ?_⟩
        simpa [e] using hp.2 t ht
      obtain ⟨i,j⟩ := strict z h
      exact d.eventually (below_segment axes cv ha.1 rfl hb.1 (contact_value hb ha)
        hp.1 low (by rw [map_sub,height,e];ring) i j)
    · have lt : n a < n (z-v) := by rw [map_sub,height];linarith
      filter_upwards [(n.continuous.continuousAt.tendsto.comp d).eventually
        (lt_mem_nhds lt)] with w hw
      exact fun he => (hw.not_ge he).elim
  filter_upwards [cap] with u hu
  ext z
  exact ⟨fun hz => ⟨hz.1,by
    have h := ha.2 (z-u) hz.2
    rwa [map_sub,sub_le_iff_le_add] at h⟩,
    fun hz => ⟨hz.1,hu z hz.1 (by rw [map_sub,sub_le_iff_le_add];exact hz.2)⟩⟩

/-- A nonempty cut strictly above a supporting line has positive area. -/
theorem cap_full (cv : Convex ℝ D) (full : (interior D).Nonempty)
    {t : ℝ} (pD : p ∈ D) (low : n p < t) :
    (interior {z ∈ D | n z ≤ t}).Nonempty := by
  have incl : interior D ∩ n ⁻¹' Iio t ⊆ {z ∈ D | n z ≤ t} :=
    fun z hz => ⟨interior_subset hz.1,le_of_lt hz.2⟩
  have h : p ∈ closure (interior D) := by
    rw [cv.closure_interior_eq_closure_of_nonempty_interior full]
    exact subset_closure pD
  have op : IsOpen (n ⁻¹' Iio t) := isOpen_Iio.preimage n.continuous
  obtain ⟨x,hx,ix⟩ := mem_closure_iff_nhds.mp h _ (op.mem_nhds low)
  exact ⟨x,interior_maximal incl (isOpen_interior.inter op) ⟨ix,hx⟩⟩

/-- No coordinate normalization of the opposing segments is needed. -/
theorem face_gap (full : (interior D).Nonempty) (ha : a ∈ contacts D n)
    (hp : p ∈ contacts D (-n)) (hne : n ≠ 0) : n p < n a := by
  by_contra! h
  have all (x) (hx : x ∈ D) : n x = n a := by
    have lo : n p ≤ n x := by simpa using hp.2 x hx
    exact le_antisymm (ha.2 _ hx) (h.trans lo)
  obtain ⟨x,hx⟩ := full
  apply hne
  apply ContinuousLinearMap.ext
  intro u
  have lim : Tendsto (fun t : ℝ => x+t • u) (𝓝[>] 0) (𝓝 x) := by
    have d : Continuous (fun t : ℝ => x+t • u) := by fun_prop
    simpa using (d.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,mem⟩ := (pos.and (lim.eventually (mem_interior_iff_mem_nhds.mp hx))).exists
  have e := all _ mem
  rw [map_add,map_smul,smul_eq_mul,all _ (interior_subset hx),add_eq_left] at e
  exact (mul_eq_zero.mp e).resolve_left ht.ne'

end Matheron.Fibre.Modes.Horizontal
