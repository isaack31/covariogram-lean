import Profiles
open MeasureTheory Set Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Support function in coordinates based at c, defined on all vectors,
including non-unit sums of two directions. -/
def supportValue (K : Set E) (c u : E) : ℝ := sSup ((fun x => ⟪u, x - c⟫) '' K)

variable {K : Set E}

theorem Body.max_support (hK : Body K) (c u : E) :
    ∃ x ∈ K, supportValue K c u = ⟪u, x - c⟫ ∧ ∀ y ∈ K, ⟪u, y - c⟫ ≤ ⟪u, x - c⟫ :=
  hK.compact.exists_sSup_image_eq_and_ge (hK.full.mono interior_subset)
    (continuous_const.inner (continuous_id.sub continuous_const)).continuousOn

theorem Body.le_support (hK : Body K) (c u : E) {x : E} (hx : x ∈ K) :
    ⟪u, x - c⟫ ≤ supportValue K c u := by
  obtain ⟨y, _, ey, eq⟩ := hK.max_support c u
  rw [ey]
  exact eq _ hx

/-- Continuity uses only compactness and Cauchy--Schwarz. -/
theorem Body.continuous_support (hK : Body K) (c : E) :
    Continuous (supportValue K c) := by
  obtain ⟨B, hB⟩ := hK.compact.exists_bound_of_continuousOn
    (continuous_id.sub (continuous_const (y := c))).continuousOn
  have up (u v : E) : supportValue K c u - supportValue K c v ≤ |B| * dist u v := by
    obtain ⟨x, hx, ex, _⟩ := hK.max_support c u
    have bn : ‖x - c‖ ≤ |B| := (hB x hx).trans (le_abs_self _)
    calc
      _ ≤ ⟪u - v, x - c⟫ := by
        rw [ex, inner_sub_left]
        exact sub_le_sub_left (hK.le_support c v hx) _
      _ ≤ ‖u - v‖ * ‖x - c‖ := real_inner_le_norm _ _
      _ ≤ _ := by
        rw [dist_eq_norm, mul_comm |B|]
        exact mul_le_mul_of_nonneg_left bn (norm_nonneg _)
  apply (LipschitzWith.of_dist_le_mul (K := ⟨|B|, abs_nonneg B⟩) ?_).continuous
  intro u v
  rw [Real.dist_eq]
  exact abs_sub_le_iff.mpr ⟨up u v, by rw [dist_comm]; exact up v u⟩

def Body.support (hK : Body K) (c : E) : C(E, ℝ) :=
  ⟨supportValue K c, hK.continuous_support c⟩

theorem Body.support_recenter (hK : Body K) (c u : E) :
    supportValue K c u = supportValue K 0 u - ⟪u,c⟫ := by
  obtain ⟨x, hx, ex, _⟩ := hK.max_support c u
  obtain ⟨y, hy, ey, _⟩ := hK.max_support 0 u
  have a := hK.le_support 0 u hx
  have b := hK.le_support c u hy
  rw [sub_zero] at ey a
  rw [inner_sub_right] at ex b
  linarith

def Contact (K : Set E) (c u v : E) : Prop :=
  ∃ x ∈ K, ⟪u, x - c⟫ = supportValue K c u ∧ ⟪v, x - c⟫ = supportValue K c v

theorem Body.contact_of_sum (hK : Body K) {c u v : E}
    (h : supportValue K c u + supportValue K c v ≤ supportValue K c (u + v)) :
    Contact K c u v := by
  obtain ⟨x, hx, ex, _⟩ := hK.max_support c (u + v)
  rw [ex, inner_add_left] at h
  have a := hK.le_support c u hx
  have b := hK.le_support c v hx
  exact ⟨x, hx, by linarith, by linarith⟩

theorem Body.inball_support (hK : Body K) {c u : E} {r : ℝ} (hr : 0 ≤ r)
    (hb : closedBall c r ⊆ K) (hu : ‖u‖ = 1) : r ≤ supportValue K c u := by
  have hm : c + r • u ∈ K := hb (by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr, hu, mul_one])
  have le := hK.le_support c u hm
  simpa [real_inner_smul_right, real_inner_self_eq_norm_sq, hu] using le

private theorem projected_sq {u : E} (hu : ‖u‖ = 1) (x : E) :
    ⟪u, x⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := abs_real_inner_le_norm u x
  rw [hu, one_mul] at h
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

/-- A proof intrinsic to a real inner product space. It does not choose
coordinates or impose any angle between the two unit normals. -/
theorem Body.widths (hK : Body K) {c u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (pp : Contact K c u v) (mm : Contact K c (-u) (-v))
    (pm : Contact K c u (-v)) (mp : Contact K c (-u) v) :
    (supportValue K c u + supportValue K c (-u)) ^ 2 +
    (supportValue K c v + supportValue K c (-v)) ^ 2 ≤ diam K ^ 2 := by
  obtain ⟨p, hp, pu, pv⟩ := pp
  obtain ⟨q, hq, qu, qv⟩ := mm
  obtain ⟨z, hz, zu, zv⟩ := pm
  obtain ⟨t, ht, tu, tv⟩ := mp
  simp only [inner_neg_left, inner_sub_right] at pu pv qu qv zu zv tu tv
  let x := p - q
  let y := z - t
  have h1 : ⟪u, x + y⟫ = 2 * (supportValue K c u + supportValue K c (-u)) := by
    simp only [x, y, inner_add_right, inner_sub_right]
    linarith
  have h2 : ⟪v, x - y⟫ = 2 * (supportValue K c v + supportValue K c (-v)) := by
    simp only [x, y, inner_sub_right]
    linarith
  have a := projected_sq hu (x + y)
  have b := projected_sq hv (x - y)
  rw [h1, norm_add_sq_real] at a
  rw [h2, norm_sub_sq_real] at b
  have hx : ‖x‖ ≤ diam K := by
    simpa [x, dist_eq_norm] using dist_le_diam_of_mem hK.compact.isBounded hp hq
  have hy : ‖y‖ ≤ diam K := by
    simpa [y, dist_eq_norm] using dist_le_diam_of_mem hK.compact.isBounded hz ht
  linarith only [a, b, pow_le_pow_left₀ (norm_nonneg _) hx 2,
    pow_le_pow_left₀ (norm_nonneg _) hy 2]

/-- The limiting normal average is hᵒ + τ hᵉ. Here the even part is
multiplied by τ, in contrast with the action on area tests. -/
def profile (p τ : C(E, ℝ)) (u : E) : ℝ :=
  (p u - p (-u) + τ u * (p u + p (-u))) / 2

def ProfileBound (p τ : C(E, ℝ)) : Prop :=
  ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 →
    profile p τ u - profile p τ (-v) ≤ p (u + v)

theorem Body.contact_of_profile (hK : Body K) {c : E} {τ : C(E, ℝ)}
    (he : ∀ u, τ (-u) = τ u) (hb : ProfileBound (hK.support c) τ)
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (up : τ u = 1) (vn : τ v = -1) :
    Contact K c u v := by
  apply hK.contact_of_sum
  have h := hb u v hu hv
  simp only [profile, he, up, vn, neg_neg] at h
  change hK.support c u + hK.support c v ≤ hK.support c (u + v)
  linarith

/-- The two widths and all four corners use the same pair of normals.
Stating them at the origin makes the conclusion independent of the inball. -/
structure SupportRectangle (K : Set E) (r : ℝ) (u v : E) : Prop where
  unit_u : ‖u‖ = 1
  unit_v : ‖v‖ = 1
  ne : u ≠ v
  ne_neg : u ≠ -v
  width_u : 2*r < supportValue K 0 u + supportValue K 0 (-u)
  width_v : 2*r < supportValue K 0 v + supportValue K 0 (-v)
  pp : Contact K 0 u v
  pm : Contact K 0 u (-v)
  mp : Contact K 0 (-u) v
  mm : Contact K 0 (-u) (-v)

theorem SupportRectangle.diameter_gt {r : ℝ} {u v : E} (s : SupportRectangle K r u v)
    (hK : Body K) (hr : 0 ≤ r) : 2 * Real.sqrt 2 * r < diam K := by
  have pos : 0 ≤ 2*r := by positivity
  have strict := add_lt_add (pow_lt_pow_left₀ s.width_u pos (by decide : 2 ≠ 0))
    (pow_lt_pow_left₀ s.width_v pos (by decide : 2 ≠ 0))
  have bound := strict.trans_le (hK.widths s.unit_u s.unit_v s.pp s.mm s.pm s.mp)
  apply (sq_lt_sq₀ (by positivity) diam_nonneg).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith only [bound]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {τ : C(E, ℝ)}

theorem Body.rectangle_of_comparison (hK : Body K) {c : E} {r : ℝ} (hr : 0 ≤ r)
    (ball : closedBall c r ⊆ K) (h : Comparison μ ν τ) (hb : ProfileBound (hK.support c) τ)
    (h₁ : areaTest μ (hK.support c) < areaTest ν (hK.support c))
    (h₂ : areaTest μ (hK.support c) < areaTest ν (reflect (hK.support c))) :
    ∃ u v, SupportRectangle K r u v := by
  obtain ⟨u, v, hu, hv, up, vn, au, av⟩ := h.directions _ h₁ h₂
  have wide {w : E} (hw : ‖w‖ = 1) (gap : supportValue K c w < supportValue K c (-w)) :
      2*r < supportValue K 0 w + supportValue K 0 (-w) := by
    have low := hK.inball_support hr ball hw
    rw [hK.support_recenter c w, hK.support_recenter c (-w), inner_neg_left] at gap
    rw [hK.support_recenter] at low
    linarith
  have meet {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (a : τ x = 1) (b : τ y = -1) :
      Contact K 0 x y := by
    obtain ⟨z,hz,s,t⟩ := hK.contact_of_profile h.even hb hx hy a b
    simp only [inner_sub_right, hK.support_recenter c, sub_left_inj] at s t
    exact ⟨z, hz, by simpa using s, by simpa using t⟩
  have mu : ‖-u‖ = 1 := by simpa using hu
  have mv : ‖-v‖ = 1 := by simpa using hv
  have un := (h.even u).trans up
  have vp := (h.even v).trans vn
  exact ⟨u, v, hu, hv, fun e => by rw [e, vn] at up; norm_num at up,
    fun e => by rw [e, vp] at up; norm_num at up, wide hu au, wide hv av,
    meet hu hv up vn, meet hu mv up vp, meet mu hv un vn, meet mu mv un vp⟩

theorem Body.diameter_of_comparison (hK : Body K) {c : E} {r : ℝ} (hr : 0 ≤ r)
    (ball : closedBall c r ⊆ K) (h : Comparison μ ν τ) (hb : ProfileBound (hK.support c) τ)
    (h₁ : areaTest μ (hK.support c) < areaTest ν (hK.support c))
    (h₂ : areaTest μ (hK.support c) < areaTest ν (reflect (hK.support c))) :
    2 * Real.sqrt 2 * r < diam K := by
  obtain ⟨_, _, s⟩ := hK.rectangle_of_comparison hr ball h hb h₁ h₂
  exact s.diameter_gt hK hr

end Matheron
