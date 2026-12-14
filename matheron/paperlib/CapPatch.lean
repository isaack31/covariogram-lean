import LensCapGeometry

open Set Filter MeasureTheory
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

variable {D S : Set Base} {r : Base → ℝ}

open Metric
variable {n τ : RealTest} {a b p q x y : Base}

/-- Near x the value depends only on the height n, including on the
boundary. All values compared belong to the actual base. -/
def LayeredAt (D : Set Base) (r : Base → ℝ) (n : RealTest) (x : Base) : Prop :=
  ∃ R > 0, ∀ z ∈ ball x R ∩ D, ∀ w ∈ ball x R ∩ D, n z = n w → r z = r w

private theorem close_levels (cv : Convex ℝ D) (c : ContinuousOn r D)
    {R t : ℝ} (pD : p ∈ D) (low : n p < t) (high : ∀ z ∈ D, n z ≤ t)
    (below : ∀ z ∈ ball x R ∩ D, ∀ w ∈ ball x R ∩ D,
      n z = n w → n z < t → r z = r w) :
    ∀ z ∈ ball x R ∩ D, ∀ w ∈ ball x R ∩ D, n z = n w → r z = r w := by
  let f (z : Base) (u : ℝ) := (1-u) • z + u • p
  have pos : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u := self_mem_nhdsWithin
  have lim (z) : Tendsto (f z) (𝓝[>] 0) (𝓝 z) := by
    have d : Continuous (f z) := by unfold f;fun_prop
    simpa [f] using (d.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have mem {z} (hz : z ∈ ball x R ∩ D) : ∀ᶠ u in 𝓝[>] (0:ℝ), f z u ∈ ball x R ∩ D := by
    filter_upwards [pos,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
      (lim z).eventually (isOpen_ball.mem_nhds hz.1)] with u h j l
    exact ⟨l,cv hz.2 pD (sub_nonneg.mpr (le_of_lt j)) h.le (by ring)⟩
  have atD {z} (hz : z ∈ ball x R ∩ D) : Tendsto (r ∘ f z) (𝓝[>] 0) (𝓝 (r z)) :=
    (c z hz.2).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨lim z,(mem hz).mono (fun _ h => h.2)⟩)
  intro z hz w hw eq
  apply tendsto_nhds_unique_of_eventuallyEq (atD hz) (atD hw)
  filter_upwards [pos,mem hz,mem hw,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with u h j l m
  apply below _ j _ l
  · simp only [f,map_add,map_smul,eq]
  · simp only [f,map_add,map_smul,smul_eq_mul]
    have g := mul_le_mul_of_nonneg_left (high _ hz.2) (sub_nonneg.mpr (le_of_lt m))
    linarith only [g,mul_lt_mul_of_pos_left low h]

theorem MomentEven.layered_of_cap (h : MomentEven D r 1) (k : IsCompact D) (b : ConcaveOn ℝ D r)
    (c : ContinuousOn r D) (full : (interior D).Nonempty)
    (hx : x ∈ contacts D n) (hy : y ∈ contacts D (-n)) (low : n y < n x)
    (cap : ∀ᶠ v in 𝓝 (y-x), lens D v = {z ∈ D | n z ≤ n x + n v}) :
    LayeredAt D r n x := by
  obtain ⟨R,pos,sub⟩ := Metric.mem_nhds_iff.mp
    ((continuous_const.sub continuous_id : Continuous (fun z : Base => y-z)).continuousAt.eventually cap : ∀ᶠ z in 𝓝 x, lens D (y-z) = {w ∈ D | n w ≤ n x + n (y-z)})
  refine ⟨R,pos,close_levels b.1 c hy.1 low hx.2 ?_⟩
  intro z hz w hw e l
  let d := (1/2:ℝ)
  let m := d • z + d • w
  have sum : d + d = 1 := by unfold d;norm_num
  have half : 0 ≤ d := by unfold d;norm_num
  have hm : m ∈ ball x R := convex_ball x R hz.1 hw.1 half half sum
  have eq : n m = n z := by
    unfold m
    rw [map_add,map_smul,map_smul,← e,
      ← add_smul,sum,one_smul]
  let S := {u ∈ D | n u ≤ n x+(n y-n z)}
  have id (u) (hu : u ∈ ball x R) (nu : n u = n z) : lens D (y-u) = S := by
    have j : lens D (y-u) = {w ∈ D | n w ≤ n x + n (y-u)} := sub hu
    rwa [map_sub,nu] at j
  have i : n y < n x+(n y-n z) := by linarith
  have mid : y-m = d • (y-z) + d • (y-w) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,sum,one_smul]
  have result := h.slide_equal k b c mid (id _ hz.1 rfl) (id _ hm eq) (id _ hw.1 e.symm)
    (cap_full b.1 full hy.1 i) (show y ∈ S from ⟨hy.1,i.le⟩)
  simpa only [sub_sub_cancel] using result

/-- Each interior point of a strictly longer face has a full nearby
band of parallel level segments. The short face may be a singleton. -/
theorem MomentEven.layered (h : MomentEven D r 1) (k : IsCompact D)
    (cv : ConcaveOn ℝ D r) (c : ContinuousOn r D) (full : (interior D).Nonempty)
    (hn : n ≠ 0) (axes : ∀ u v, n u = n v → τ u = τ v → u = v)
    (ha : a ∈ contacts D n) (hb : b ∈ contacts D n)
    (hp : p ∈ contacts D (-n)) (hq : q ∈ contacts D (-n))
    (bounds : ∀ z ∈ contacts D (-n), τ z ∈ Icc (τ p) (τ q))
    (wide : τ q-τ p < τ b-τ a) (hx : x ∈ contacts D n)
    (inside : τ x ∈ Ioo (τ a) (τ b)) : LayeredAt D r n x := by
  let s := (τ x-τ a)/(τ b-τ a)
  have dn := sub_pos.mpr (inside.1.trans inside.2)
  have pos : 0 < s := div_pos (sub_pos.mpr inside.1) dn
  have lt : s < 1 := (div_lt_one dn).mpr (sub_lt_sub_right inside.2 _)
  let y := (1-s) • p + s • q
  have hy : y ∈ contacts D (-n) :=
    convex_contacts cv.1 (-n) hp hq (sub_nonneg.mpr lt.le) pos.le (by ring)
  have low := face_gap full ha hy hn
  have he := contact_value hx ha
  apply h.layered_of_cap k cv c full hx hy (he.symm ▸ low)
  rw [he]
  refine cap_near k cv.1 axes ha hb hy low (map_sub n y x |>.trans (by rw [he])) ?_
  have t : s * (τ b-τ a) = τ x-τ a := div_mul_cancel₀ _ dn.ne'
  intro z hz
  obtain ⟨i,j⟩ := bounds z hz
  unfold y
  simp only [map_sub,map_add,map_smul,smul_eq_mul]
  constructor
  · linarith only [i,t,mul_lt_mul_of_pos_left wide pos]
  · linarith only [j,t,mul_lt_mul_of_pos_left wide (sub_pos.mpr lt)]

end Matheron.Fibre.Modes.Horizontal
