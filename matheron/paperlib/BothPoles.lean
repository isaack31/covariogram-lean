import FrontMeans

/-! A positive lower bound for the ratio transports uniqueness of
the supporting normal to the opposite point. -/
open Set MeasureTheory Filter Metric Matheron.Surface Matheron.Boundary Matheron.Liu
open scoped ENNReal Pointwise Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact.Facet
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Axes" => OrthonormalBasis (Fin 2) ℝ X
local notation "Frame" => (E ≃L[ℝ] (X × Y))
variable {K L P Q : Set E} {D : Set X} {hD : Body D} {n : X} {e : Frame} {b : C(E,ℝ)}


private theorem unique_ray {p w : X} (reg : RegularPole D p n) (nw : w ≠ 0)
    (peak : supportsAt D p w) : w = ‖w‖ • n := by
  have pos := norm_pos_iff.mpr nw
  have h : ‖w‖⁻¹ • w = n := by
    refine reg.2 _ (mem_sphere_zero_iff_norm.mpr ?_) ?_
    · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ pos.ne']
    intro x hx
    rw [real_inner_smul_left,real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (peak _ hx) (by positivity)
  rw [← h,smul_inv_smul₀ pos.ne']

private theorem opposite_tilt (hD : Body D) {p q v : X} {a : ℝ} (pa : 0 < a)
    (ratio : SupportRatio D p q n a) (one : ‖n‖ = 1) (reg : RegularPole D p n)
    (base : supportsAt D q (-n)) (normal : supportsAt D q v) : ∃ c : ℝ, v = c • n := by
  have near : Tendsto (fun t : ℝ => n - t • v) (𝓝[>] 0) (𝓝 n) := by
    simpa using (show Continuous (fun t : ℝ => n - t • v) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  have nz : n ≠ 0 := norm_ne_zero_iff.mp (one.trans_ne one_ne_zero)
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,pt,ne,le⟩ := (pos.and (near.eventually
    ((eventually_ne_nhds nz).and (ratio.1 (a/2) ⟨half_pos pa,half_lt_self pa⟩)))).exists
  let w := n - t • v
  have peak : supportsAt D q (-w) := by
    intro x hx
    simp only [w,neg_sub,inner_sub_left,real_inner_smul_left]
    have b := base _ hx
    rw [inner_neg_left,inner_neg_left] at b
    exact sub_le_sub (mul_le_mul_of_nonneg_left (normal _ hx) pt.le) (neg_le_neg_iff.mp b)
  have h : supportValue D p w ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (half_pos pa)
    apply le.trans
    obtain ⟨x,hx,eq,_⟩ := hD.max_support q (-w)
    rw [eq,inner_sub_right]
    exact sub_nonpos.mpr (peak x hx)
  have along : supportsAt D p w := by
    intro x hx
    have d := (hD.le_support p w hx).trans h
    rwa [inner_sub_right,sub_nonpos] at d
  have eq := unique_ray reg ne along
  have tv : t • v = (1-‖w‖) • n := by
    rw [sub_smul,one_smul,← eq]
    exact (sub_sub_cancel n (t • v)).symm
  exact ⟨t⁻¹ * (1-‖w‖),by rw [mul_smul,← tv,inv_smul_smul₀ pt.ne']⟩

theorem regular_rear (hD : Body D) (one : ‖n‖ = 1) (poles : GoodPoles D n)
    {p q : X} {a : ℝ} (hp : p ∈ D) (hq : q ∈ D)
    (front : supportsAt D p n) (base : supportsAt D q (-n))
    (pa : 0 < a) (ratio : SupportRatio D p q n a) : RegularPole D q (-n) := by
  have rear : ‖-n‖ = 1 := by rwa [norm_neg]
  obtain ⟨⟨x,hx,peak,reg⟩,sub⟩ := poles
  have same := reg.1 p hp (le_antisymm (peak _ hp) (front _ hx))
  subst p
  constructor
  · intro y hy eq
    exact sub ⟨hy,-n,rfl,rear,fun z hz => (base _ hz).trans_eq eq.symm⟩ ⟨hq,-n,rfl,rear,base⟩
  intro v hv normal
  obtain ⟨c,rfl⟩ := opposite_tilt hD pa ratio one reg base normal
  rw [mem_sphere_zero_iff_norm,norm_smul,one,mul_one,Real.norm_eq_abs] at hv
  rcases (abs_eq zero_le_one).mp hv with rfl | rfl
  · rw [one_smul] at normal
    have e := reg.1 q hq (le_antisymm (peak _ hq) (normal _ hx))
    subst q
    have bad := reg.2 _ (mem_sphere_zero_iff_norm.mpr rear) base
    have h := congrArg (fun w : X => ⟪w,n⟫) bad
    norm_num [inner_neg_left,real_inner_self_eq_norm_sq,one] at h
  exact neg_one_smul ℝ n

end Matheron.Contact.Facet
