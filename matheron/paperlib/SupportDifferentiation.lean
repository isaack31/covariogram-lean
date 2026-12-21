import AngularRatios
import SlopeSupport

/-! Identification of the common one-sided derivative with the ratio
of the two based support functions near an actual unit normal. -/
open Set MeasureTheory Filter Metric Matheron.Surface
open scoped ENNReal Pointwise Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact.Facet
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Axes" => OrthonormalBasis (Fin 2) ℝ X
variable {D : Set X} {p n : X}

open Matheron.Boundary
variable {hd : Body D} {b : Axes} {G : AngularPatch (surface (body hd))} {θ : ℝ≥0∞}
    {q : X} {a : ℝ}

private theorem peak_slope (pos : 0 < ⟪b 0,n⟫) :
    supportsAt D p (slopeDir b (tilt b n)) ↔ supportsAt D p n := by
  have eq : ⟪b 0,n⟫ • slopeDir b (tilt b n) = n := tilt_axis b n pos
  constructor
  · intro l z hz
    conv_lhs => rw [← eq,real_inner_smul_left]
    conv_rhs => rw [← eq,real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (l z hz) pos.le
  intro l z hz
  have h := l z hz
  exact le_of_mul_le_mul_left (by
    rw [← real_inner_smul_left,← real_inner_smul_left,eq]
    exact h) pos

private theorem support_scale (hd : Body D) (p u : X) {s : ℝ} (pos : 0 < s) :
    supportValue D p (s • u) = s * supportValue D p u := by
  obtain ⟨v,hv,eq,_⟩ := hd.max_support p (s • u)
  obtain ⟨w,hw,e,_⟩ := hd.max_support p u
  apply le_antisymm
  · rw [eq,real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (hd.le_support _ _ hv) pos.le
  rw [e,← real_inner_smul_left]
  exact hd.le_support _ _ hw

theorem support_ratio_of_open (hd : Body D) (pos : 0 < ⟪b 0,n⟫)
    (hp : p ∈ D) (hq : q ∈ D) (front : supportsAt D p n) (rear : supportsAt D q (-n))
    (fp : ∀ z ∈ D, supportsAt D z n → z = p) (rq : ∀ z ∈ D, supportsAt D z (-n) → z = q)
    (pa : 0 ≤ a) (ratio : OpenRatio (chartMass (surface (body hd)) b)
      (rearMass (surface (body hd)) b) (tilt b n) a) : SupportRatio D p q n a := by
  let x := tilt b n
  let f := supportTrace D p b
  let g := supportTrace D q (reversed b)
  have f0 : supportsAt D p (slopeDir b x) := (peak_slope pos).mpr front
  have opp (z : X) : supportsAt D z (slopeDir (reversed b) x) ↔ supportsAt D z (-n) := by
    have pr : 0 < ⟪reversed b 0,-n⟫ := by simpa using pos
    have eq : tilt (reversed b) (-n) = x := by simp [x,tilt]
    rw [← eq]
    exact peak_slope pr
  have g0 := (opp q).mpr rear
  have φ := slope_control hd hp f0 fun z hz h => fp z hz ((peak_slope pos).mp h)
  have ψ := slope_control hd hq g0 fun z hz h => rq z hz ((opp z).mp h)
  rw [reversed_mass] at ψ
  have comp := ratio.increments pa φ ψ (zero_lt_one.trans_le (ArcChart.one_le_scale x))
  have fe : f x = 0 := by
    unfold f
    rw [trace_attained hd hp f0,sub_self,inner_zero_right]
  have ge : g x = 0 := by
    unfold g
    rw [trace_attained hd hq g0,sub_self,inner_zero_right]
  have near : Tendsto (tilt b) (𝓝 n) (𝓝 x) := by
    unfold x tilt
    exact (continuous_const.inner continuous_id).continuousAt.div
      (continuous_const.inner continuous_id).continuousAt pos.ne'
  have pp : ∀ᶠ v in 𝓝 n, 0 < ⟪b 0,v⟫ :=
    (continuous_const.inner continuous_id).continuousAt.eventually (lt_mem_nhds pos)
  have scale (v : X) (pv : 0 < ⟪b 0,v⟫) :
      supportValue D p v = ⟪b 0,v⟫ * (f (tilt b v) - f x) ∧
      supportValue D q (-v) = ⟪b 0,v⟫ * (g (tilt b v) - g x) := by
    rw [fe,ge,sub_zero,sub_zero]
    unfold f g supportTrace
    rw [reversed_slope,← support_scale hd _ _ pv,← support_scale hd _ _ pv,smul_neg]
    simp only [slopeDir,tilt_axis b v pv,and_self]
  constructor
  · intro k hk
    filter_upwards [pp,near.eventually (comp.1 k hk)] with v pv h
    rw [(scale v pv).1,(scale v pv).2,mul_left_comm]
    exact mul_le_mul_of_nonneg_left h pv.le
  intro k hk
  filter_upwards [pp,near.eventually (comp.2 k hk)] with v pv h
  rw [(scale v pv).1,(scale v pv).2,mul_left_comm k]
  exact mul_le_mul_of_nonneg_left h pv.le

/-- The non-atomic asymmetric part supplies a ratio strictly below one.
The coefficient is determined before choosing the support points. -/
theorem DeficitOn.support_ratios (d : DeficitOn hd b G θ) :
    ∀ᵐ n ∂(surface (body hd)).restrict G.start, ∃ a ∈ Ico (0:ℝ) 1,
      OpenRatio (chartMass (surface (body hd)) b) (rearMass (surface (body hd)) b)
        (tilt b n) a ∧
      ∀ p ∈ D, ∀ q ∈ D, supportsAt D p n → supportsAt D q (-n) → SupportRatio D p q n a := by
  let μ := surface (body hd)
  let m := chartMass μ b
  let m' := rearMass μ b
  let C := tilt b '' G.start
  obtain ⟨mc,bound,atoms⟩ := d.chart_transfer (tilt_measurable b)
  have almost : ∀ᵐ t ∂m.restrict C, ∃ a ∈ Ico (0:ℝ) 1, OpenRatio m m' t a := by
    filter_upwards [ae_restrict_mem mc,ae_restrict_of_ae (ae_open_ratio m m'),
      ae_strict_ratio mc d.2.2.2.2.1 bound] with t ht both strict
    obtain ⟨z,w⟩ := atoms t ht
    obtain ⟨a,pa,r⟩ := both z w
    exact ⟨a,⟨pa,strict z w a r⟩,r⟩
  filter_upwards [ae_restrict_mem G.compact.measurableSet,d.lift_ae almost] with n hn h
  obtain ⟨a,pa,r⟩ := h
  refine ⟨a,pa,r,?_⟩
  intro p hp q hq f g
  obtain ⟨pos,pol,_⟩ := d.2.2.2.1 n (G.sub hn)
  have unit := mem_sphere_zero_iff_norm.mp (d.2.2.1 (G.sub hn))
  apply support_ratio_of_open hd (lt_of_lt_of_le (by norm_num) pos) hp hq f g _ _ pa.1 r
  · obtain ⟨z,hz,sz,reg⟩ := pol.1
    have eq (w : X) (hw : w ∈ D) (s : supportsAt D w n) :=
      reg.1 w hw (le_antisymm (sz w hw) (s _ hz))
    exact fun w hw s => (eq w hw s).trans (eq _ hp f).symm
  · intro w hw s
    have neg : ‖-n‖ = 1 := by rwa [norm_neg]
    exact pol.2 ⟨hw,-n,rfl,neg,s⟩ ⟨hq,-n,rfl,neg,g⟩

end Matheron.Contact.Facet
