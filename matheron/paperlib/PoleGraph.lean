import TangentChords
import EndCoordinates

/-! The boundary depth in an orthonormal contact frame.
Uniqueness of the unit normal supplies an interior cone. -/
open Set MeasureTheory Filter Metric Matheron.Boundary
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact.Tangential
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => EuclideanSpace ℝ (Fin 4)
variable {D : Set Plane} {n : Plane} {δ M : ℝ} {K : Set (Plane × Fibre)}

def poleDepth (D : Set Plane) (A : ArcChart) (x : ℝ) :=
  sInf {z : ℝ | A.pointAt x z ∈ D}

private theorem cone (hD : Body D) (A : SideChart D n δ M)
    (reg : RegularPole D A.chart.p n) :
    ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), |p.1| ≤ p.2 → A.chart.pointAt p.1 p.2 ∈ D := by
  let f (p : ℝ × ℝ) := A.chart.pointAt p.1 p.2
  have link : Tendsto f (𝓝 0) (𝓝 A.chart.p) := by
    simpa [f,ArcChart.pointAt] using (show Continuous f by unfold f ArcChart.pointAt; fun_prop).tendsto 0
  let C := {p : ℝ × ℝ | |p.1| ≤ p.2}
  apply (link.eventually (local_level (D := f '' C) hD.compact hD.convex A.pole ?_)).mono
  · exact fun p hp mem => hp (mem_image_of_mem f mem)
  intro v hv normal
  rw [reg.2 v hv normal]
  have atn : |⟪n,A.chart.e 0⟫| < ⟪n,A.chart.e 1⟫ := by
    have h : |⟪A.chart.e 1,A.chart.e 0⟫| < ⟪A.chart.e 1,A.chart.e 1⟫ := by
      simp [A.chart.e.inner_eq_ite]
    exact (congrArg (fun x => |⟪x,A.chart.e 0⟫| < ⟪x,A.chart.e 1⟫) A.normal).mp h
  have op : IsOpen {w : Plane | |⟪w,A.chart.e 0⟫| < ⟪w,A.chart.e 1⟫} :=
    isOpen_lt (continuous_id.inner continuous_const).abs (continuous_id.inner continuous_const)
  filter_upwards [op.mem_nhds atn] with w hw
  change |⟪w,A.chart.e 0⟫| < ⟪w,A.chart.e 1⟫ at hw
  refine ⟨A.chart.p,A.pole,?_⟩
  rintro _ ⟨⟨x,z⟩,hx,rfl⟩
  change |x| ≤ z at hx
  have b : x*⟪w,A.chart.e 0⟫ ≤ z*⟪w,A.chart.e 1⟫ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hx hw.le (abs_nonneg _) ((abs_nonneg _).trans hx)
  change ⟪w,A.chart.pointAt x z⟫ ≤ _
  rw [ArcChart.pointAt,inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  linarith only [b]

private theorem depth_cone (hD : Body D) (A : SideChart D n δ M)
    (reg : RegularPole D A.chart.p n) :
    ∃ ε > 0, ∀ x z : ℝ, |x| ≤ z → z < ε → A.chart.pointAt x z ∈ D := by
  obtain ⟨ε,pos,inc⟩ := Metric.mem_nhds_iff.mp (cone hD A reg)
  refine ⟨ε,pos,fun x z l u => ?_⟩
  have nn := (abs_nonneg _).trans l
  have small : (x,z) ∈ ball (0:ℝ × ℝ) ε := by
    rw [mem_ball_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg nn]
    exact max_lt (l.trans_lt u) u
  exact @inc (x,z) small l

theorem regular_graph (hD : Body (Prod.fst '' K)) (A : SideChart (Prod.fst '' K) n δ M)
    (reg : RegularPole (Prod.fst '' K) A.chart.p n) :
    let β := poleDepth (Prod.fst '' K) A.chart
    LocalGraph K A.chart β ∧ ContinuousAt β 0 ∧ β 0 = 0 ∧
      ∀ᶠ x in 𝓝 (0:ℝ), endPoint A.chart β x ∈ Prod.fst '' K ∧ β x ≤ |x| := by
  intro β
  have nonneg (x z : ℝ) (hz : A.chart.pointAt x z ∈ Prod.fst '' K) : 0 ≤ z := by
    have dep : A.chart.depth (A.chart.pointAt x z) = z := by
      simp [ArcChart.pointAt,ArcChart.depth,inner_sub_right,inner_add_right,
        real_inner_smul_right,A.chart.e.inner_eq_ite]
    have up := hD.le_support 0 n hz
    rw [sub_zero] at up
    rw [← dep,A.depth]
    exact sub_nonneg.mpr up
  obtain ⟨ε,pos,cut⟩ := depth_cone hD A reg
  let S (x) := {z : ℝ | A.chart.pointAt x z ∈ Prod.fst '' K}
  have bd (x) : 0 ∈ lowerBounds (S x) := fun z hz => nonneg x z hz
  have near (x : ℝ) (hx : |x| < ε) :
      0 ≤ β x ∧ endPoint A.chart β x ∈ Prod.fst '' K ∧ β x ≤ |x| := by
    have mem : |x| ∈ S x := cut _ _ le_rfl hx
    have ne : (S x).Nonempty := ⟨_,mem⟩
    have cl : IsClosed (S x) := hD.compact.isClosed.preimage
      (show Continuous (A.chart.pointAt x) by unfold ArcChart.pointAt; fun_prop)
    exact ⟨le_csInf ne (bd x),cl.csInf_mem ne ⟨0,bd x⟩,csInf_le ⟨0,bd x⟩ mem⟩
  have small : ∀ᶠ x in 𝓝 (0:ℝ), |x| < ε/2 :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds (by simpa using half_pos pos))
  have z := near 0 (by simpa using pos)
  have at0 : β 0 = 0 := le_antisymm (by simpa using z.2.2) z.1
  refine ⟨⟨ε/2,half_pos pos,?_⟩,?_,at0,?_⟩
  · filter_upwards [small] with x hx
    exact ⟨(near x (hx.trans (half_lt_self pos))).1,cut x _ hx.le (half_lt_self pos),
      fun z hz => csInf_le ⟨0,bd x⟩ hz⟩
  · rw [ContinuousAt,at0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (show Tendsto (fun x : ℝ => |x|) (𝓝 0) (𝓝 0) by simpa using continuous_abs.tendsto (0:ℝ)) ?_ ?_
    · exact small.mono fun x hx => (near x (hx.trans (half_lt_self pos))).1
    · exact small.mono fun x hx => (near x (hx.trans (half_lt_self pos))).2.2
  · exact small.mono fun x hx => (near x (hx.trans (half_lt_self pos))).2

end Matheron.Contact.Tangential
