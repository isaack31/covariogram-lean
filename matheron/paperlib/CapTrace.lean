import CapPatch

open Set Filter MeasureTheory
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

variable {D S : Set Base} {r : Base → ℝ}

open Metric
variable {n τ : RealTest} {a b p q : Base}

/-- A segment with locally constant open trace has constant closed
trace. The endpoints are included by relative continuity. -/
theorem flat_trace (cv : Convex ℝ D) (c : ContinuousOn r D)
    (ha : a ∈ contacts D n) (hb : b ∈ contacts D n) (lt : τ a < τ b)
    (bound : ∀ x ∈ contacts D n, τ x ∈ Icc (τ a) (τ b))
    (near : ∀ x ∈ contacts D n, τ x ∈ Ioo (τ a) (τ b) → LayeredAt D r n x) :
    ∀ x ∈ contacts D n, r x = r a := by
  let S := contacts D n ∩ τ ⁻¹' Ioo (τ a) (τ b)
  have f := convex_contacts cv n
  have g : Convex ℝ S := f.inter ((convex_Ioo _ _).linear_preimage τ.toLinearMap)
  obtain ⟨t,i,j⟩ := exists_between lt
  obtain ⟨z,hz,e⟩ := f.isPreconnected.intermediate_value ha hb τ.continuous.continuousOn
    (show t ∈ Icc (τ a) (τ b) from ⟨i.le,j.le⟩)
  have iz : τ z ∈ Ioo (τ a) (τ b) := e.symm ▸ (show t ∈ Ioo (τ a) (τ b) from ⟨i,j⟩)
  have loc (x) (hx : x ∈ S) : ∀ᶠ y in 𝓝[S] x, r x = r y := by
    obtain ⟨R,hR,eq⟩ := near x hx.1 hx.2
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hR)]
      with y hy l
    exact eq x ⟨mem_ball_self hR,hx.1.1⟩ y ⟨l,hy.1.1⟩ (contact_value hx.1 hy.1)
  have constant : EqOn r (fun _ => r z) S := by
    intro x hx
    exact g.isPreconnected.induction₂ (fun u v => r u = r v) loc
      (fun _ _ _ _ _ _ i j => i.trans j) (fun _ _ _ _ i => i.symm) hx ⟨hz,iz⟩
  have dense : contacts D n ⊆ closure S := by
    intro x hx
    let m (s : ℝ) := (1-s) • x + s • z
    have d : Continuous m := by unfold m;fun_prop
    have h : Tendsto m (𝓝[>] 0) (𝓝 x) := by
      simpa [m] using (d.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    apply isClosed_closure.mem_of_tendsto h
    have pos : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
    filter_upwards [pos,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with s hp hlt
    apply subset_closure
    have u := sub_nonneg.mpr (le_of_lt hlt)
    refine ⟨f hx hz u hp.le (by ring),?_⟩
    change τ (m s) ∈ Ioo _ _
    unfold m
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    obtain ⟨l,v⟩ := bound x hx
    constructor
    · linarith only [mul_le_mul_of_nonneg_left l u,mul_lt_mul_of_pos_left iz.1 hp]
    · linarith only [mul_le_mul_of_nonneg_left v u,mul_lt_mul_of_pos_left iz.2 hp]
  have all := constant.of_subset_closure
    (c.mono (show contacts D n ⊆ D from fun _ h => h.1)) continuousOn_const inter_subset_left dense
  exact fun _ hx => (all hx).trans (all ha).symm

/-- Pair the extreme corners of opposite support faces by their unique
displacement. The lower face may consist of just one point. -/
theorem MomentEven.corner (h : MomentEven D r 1) (k : IsCompact D) (cv : Convex ℝ D)
    (full : (interior D).Nonempty) (c : ContinuousOn r D)
    (axes : ∀ u v, n u = n v → τ u = τ v → u = v)
    (ha : a ∈ contacts D n) (hp : p ∈ contacts D (-n))
    (upper : ∀ x ∈ contacts D n, τ x ≤ τ a)
    (lower : ∀ y ∈ contacts D (-n), τ p ≤ τ y) : r a = r p := by
  obtain ⟨x,⟨hx,hy⟩,eq⟩ := h.matching k cv full c (sub_mem_sub ha.1 hp.1)
  let y := x-(a-p)
  change y ∈ D at hy
  have ex (l : RealTest) : l y = l x - (l a - l p) := by simp [y]
  have i : n p ≤ n y := by simpa using hp.2 y hy
  have g := ha.2 x hx
  have t := ex n
  have u : n x = n a := by linarith
  have v : n y = n p := by linarith
  have l := upper x ⟨hx,fun z hz => (ha.2 _ hz).trans_eq u.symm⟩
  have m := lower y ⟨hy,fun z hz => (hp.2 _ hz).trans_eq (by simp [v])⟩
  have same := axes x a u (by linarith only [l,m,ex τ])
  rwa [same,sub_sub_cancel] at eq

end Matheron.Fibre.Modes.Horizontal
