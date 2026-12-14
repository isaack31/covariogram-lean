import LensEdges

open Set Filter MeasureTheory
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

variable {D S : Set Base} {r : Base → ℝ}

variable {n τ : RealTest} {M t : ℝ} {a b q x : Base}

/-- At the last height reached by a deviation, the entire section
is in the level set if the upper face is in it. -/
theorem level_at_cut (cv : Convex ℝ D) (c : ContinuousOn r D)
    (top : ∀ z ∈ contacts D n, r z = M)
    (stop : ∀ z ∈ deviation D r M, n z ≤ t)
    (hx : x ∈ D) (eq : n x = t) : r x = M := by
  by_contra ne
  apply ne
  apply top x
  refine ⟨hx,fun y hy => ?_⟩
  by_contra! gt
  let f (s : ℝ) := (1-s) • x + s • y
  have d : Continuous f := by unfold f;fun_prop
  have lim : Tendsto f (𝓝[>] 0) (𝓝 x) := by
    simpa [f] using (d.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have pos : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  have onD : ∀ᶠ s in 𝓝[>] (0:ℝ), f s ∈ D := by
    filter_upwards [pos,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with s hs h
    exact cv hx hy (sub_nonneg.mpr (le_of_lt h)) hs.le (by ring)
  obtain ⟨s,hp,mem,no⟩ := (pos.and (onD.and
    (((c x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨lim,onD⟩)).eventually_ne ne))).exists
  have le := stop _ (subset_closure ⟨mem,no⟩)
  unfold f at le
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at le
  linarith only [eq,le,mul_pos hp (sub_pos.mpr gt)]

/-- A triangle fills a relative neighbourhood of any interior point
of its base in the half-plane below that base. -/
theorem below_segment (axes : ∀ u v, n u = n v → τ u = τ v → u = v)
    (cv : Convex ℝ S) (ha : a ∈ S) (ea : n a = t) (hb : b ∈ S) (eb : n b = t)
    (hq : q ∈ S) (low : n q < t) (ex : n x = t)
    (left : τ a < τ x) (right : τ x < τ b) :
    ∀ᶠ z in 𝓝 x, n z ≤ t → z ∈ S := by
  let s (z : Base) := (n z - n q)/(t-n q)
  let u (z : Base) := τ z - (1-s z)*τ q
  have cs : Continuous s := by unfold s;fun_prop
  have cu : Continuous u := by unfold u;fun_prop
  have sx : s x = 1 := by unfold s;rw [ex,div_self (sub_pos.mpr low).ne']
  have ux : u x = τ x := by simp [u,sx]
  have hi : ∀ᶠ z in 𝓝 x, 0 < s z := cs.continuousAt.eventually
    (lt_mem_nhds (by rw [sx];exact zero_lt_one))
  have l : ∀ᶠ z in 𝓝 x, s z * τ a < u z :=
    (isOpen_lt (cs.mul continuous_const) cu).eventually_mem (by simpa [sx,ux] using left)
  have g : ∀ᶠ z in 𝓝 x, u z < s z * τ b :=
    (isOpen_lt cu (cs.mul continuous_const)).eventually_mem (by simpa [sx,ux] using right)
  filter_upwards [hi,l,g] with z hp lo up
  intro hz
  have le : s z ≤ 1 := (div_le_one (sub_pos.mpr low)).mpr
    (sub_le_sub hz le_rfl)
  let B := S ∩ n ⁻¹' {t}
  have co : Convex ℝ B := cv.inter ((convex_singleton t).linear_preimage n.toLinearMap)
  have between : u z / s z ∈ Icc (τ a) (τ b) :=
    ⟨((le_div_iff₀ hp).mpr (by rw [mul_comm];exact lo.le)),
      (div_le_iff₀ hp).mpr (by rw [mul_comm];exact up.le)⟩
  obtain ⟨p,⟨i,e⟩,w⟩ := co.isPreconnected.intermediate_value
    (show a ∈ B from ⟨ha,ea⟩) (show b ∈ B from ⟨hb,eb⟩)
    τ.continuous.continuousOn between
  change n p = t at e
  have eq : (1-s z) • q + s z • p = z := by
    apply axes
    · rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,e]
      have id : s z * (t-n q) = n z - n q := div_mul_cancel₀ _ (sub_pos.mpr low).ne'
      linarith only [id]
    · rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,w,mul_div_cancel₀ _ hp.ne']
      unfold u
      ring
  exact eq ▸ cv hq i (sub_nonneg.mpr le) hp.le (by ring)

/-- A triangular region inside a convex level set excludes deviation
contacts in the open part of its upper edge. -/
theorem no_inner_contact
    (axes : ∀ u v, n u = n v → τ u = τ v → u = v)
    (plateau : Convex ℝ {y ∈ D | r y = M})
    (stop : ∀ z ∈ deviation D r M, n z ≤ t)
    (ha : a ∈ D) (ea : n a = t) (ra : r a = M)
    (hb : b ∈ D) (eb : n b = t) (rb : r b = M)
    (hq : q ∈ D) (low : n q < t) (rq : r q = M)
    (hx : x ∈ deviation D r M) (ex : n x = t)
    (left : τ a < τ x) (right : τ x < τ b) : False := by
  have e := below_segment axes plateau ⟨ha,ra⟩ ea ⟨hb,rb⟩ eb ⟨hq,rq⟩ low ex left right
  obtain ⟨z,⟨hz,ne⟩,h⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually e).exists
  exact ne (h (stop _ (subset_closure ⟨hz,ne⟩))).2

end Matheron.Fibre.Modes.Horizontal
