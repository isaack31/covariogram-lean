import OppositeCharts
import LevelNormals

/-! A local comparison of support functions controls the two chord
endpoints separately. The same shear is used at the opposite poles. -/
open Set Filter Metric Matheron.Boundary
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
variable {D : Set Plane} {n m : Plane} {δ M : ℝ}

/-- The pole is exposed and has just one supporting unit normal. -/
def RegularPole (D : Set Plane) (p n : Plane) : Prop :=
  (∀ y ∈ D, ⟪n,y⟫ = ⟪n,p⟫ → y = p) ∧
  ∀ v ∈ sphere (0:Plane) 1, supportsAt D p v → v = n

/-- Two-sided comparison at all nearby normals, using support
functions based at the two respective contact points. -/
def SupportRatio (D : Set Plane) (p q n : Plane) (a : ℝ) : Prop :=
  (∀ b ∈ Ioo (0:ℝ) a, ∀ᶠ v in 𝓝 n, b * supportValue D p v ≤ supportValue D q (-v)) ∧
  ∀ b > a, ∀ᶠ v in 𝓝 n, supportValue D q (-v) ≤ b * supportValue D p v

private theorem pole_map (hD : Body D) {p q : Plane} (hq : q ∈ D)
    (reg : RegularPole D q (-n)) {b : ℝ} (hb : 0 < b)
    (cmp : ∀ᶠ v in 𝓝 n, b * supportValue D p v ≤ supportValue D q (-v)) :
    ∀ᶠ y in 𝓝 p, y ∈ D → q - b • (y-p) ∈ D := by
  let F (y : Plane) := q - b • (y-p)
  have link : Tendsto F (𝓝 p) (𝓝 q) := by
    simpa [F] using (show Continuous F by unfold F; fun_prop).tendsto p
  apply (link.eventually (local_level (D := F '' D) hD.compact hD.convex hq ?_)).mono
  · exact fun y hy mem => hy (mem_image_of_mem F mem)
  intro v hv normal
  rw [reg.2 v hv normal]
  have neg : Tendsto (fun w : Plane => -w) (𝓝 (-n)) (𝓝 n) := by
    simpa using continuous_neg.tendsto (-n)
  filter_upwards [neg.eventually cmp] with w hw
  rw [neg_neg] at hw
  obtain ⟨z,hz,eq,_⟩ := hD.max_support q w
  refine ⟨z,hz,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  have bound := (mul_le_mul_of_nonneg_left (hD.le_support p (-w) hy) hb.le).trans hw
  rw [eq,inner_neg_left,inner_sub_right w z q] at bound
  unfold F
  rw [inner_sub_right,real_inner_smul_right]
  linarith only [bound]

private theorem at_depth (hD : Body D) (A : SideChart D n δ M)
    (unique : ∀ y ∈ D, ⟪n,y⟫ = ⟪n,A.chart.p⟫ → y = A.chart.p) {P : Plane → Prop}
    (good : ∀ᶠ y in 𝓝 A.chart.p, y ∈ D → P y) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ y ∈ D, A.chart.depth y = t → P y := by
  obtain ⟨U,sub,op,hp⟩ := _root_.mem_nhds_iff.mp good
  have k := hD.compact.diff op
  have c : Continuous A.chart.depth := A.chart.continuous_coords.snd
  have out : (0:ℝ) ∉ A.chart.depth '' (D \ U) := by
    rintro ⟨y,⟨hy,hout⟩,eq⟩
    rw [ArcChart.depth,A.normal,inner_sub_right,sub_eq_zero] at eq
    exact hout ((unique y hy eq.symm).symm ▸ hp)
  filter_upwards [(k.image c).isClosed.isOpen_compl.mem_nhds out] with t ht y hy ey
  exact sub (show y ∈ U from Classical.byContradiction fun h => ht ⟨y,⟨hy,h⟩,ey⟩) hy

theorem support_chord_comparison (hD : Body D) (A : SideChart D n δ M) (B : SideChart D m δ M)
    (pos : 0 < δ) (opp : m = -n) (shear : A.chart.q = B.chart.q)
    (flip : B.chart.e 0 = -A.chart.e 0)
    (rb : RegularPole D B.chart.p m)
    {b : ℝ} (hb : 0 < b)
    (cmp : ∀ᶠ v in 𝓝 n, b * supportValue D A.chart.p v ≤ supportValue D B.chart.p (-v)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), b * A.left t ≤ B.left (b*t) ∧ b * A.right t ≤ B.right (b*t) := by
  subst m
  have mapPole := pole_map hD B.pole rb hb cmp
  -- A second point of the source face would give arbitrarily close
  -- points on the exposed target face. No normal at the source is used.
  have unique : ∀ y ∈ D, ⟪n,y⟫ = ⟪n,A.chart.p⟫ → y = A.chart.p := by
    intro y hy eq
    let p := A.chart.p
    have along : Tendsto (fun t : ℝ => (1-t) • p + t • y) (𝓝[>] 0) (𝓝 p) := by
      have h := (show Continuous (fun t : ℝ => (1-t) • p + t • y) by fun_prop).tendsto 0
      simp only [sub_zero,one_smul,zero_smul,add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    obtain ⟨t,h,ht⟩ := ((along.eventually mapPole).and (Ioo_mem_nhdsGT zero_lt_one)).exists
    have ins := h (hD.convex A.pole hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel _ _))
    have step : (1-t) • p + t • y - p = t • (y-p) := by
      rw [sub_smul,one_smul,smul_sub]
      abel
    change B.chart.p - b • ((1-t) • p + t • y - p) ∈ D at ins
    rw [step] at ins
    have force := rb.1 _ ins (by
      simp only [p,inner_neg_left,inner_sub_right,real_inner_smul_right,eq,sub_self,mul_zero,
        neg_zero,sub_zero])
    rw [sub_eq_self] at force
    exact sub_eq_zero.mp ((smul_eq_zero.mp ((smul_eq_zero.mp force).resolve_left hb.ne')).resolve_left ht.1.ne')
  have near := at_depth hD A unique mapPole
  have scale : Tendsto (fun t => b*t) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
      (show Tendsto (fun t => b*t) (𝓝 (0:ℝ)) (𝓝 (b*0)) from
        (continuous_const.mul continuous_id).tendsto _))
  filter_upwards [near.filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsGT pos,
    scale.eventually (gt_mem_nhds pos)] with t good ht small
  have copy (x : ℝ) (hx : (x,t) ∈ A.chart.coords '' D) :
      (b*x,b*t) ∈ B.chart.coords '' D := by
    obtain ⟨y,hy,id⟩ := hx
    have dep : A.chart.depth y = t := congrArg Prod.snd id
    refine ⟨_,good y hy dep,?_⟩
    change B.chart.coords (B.chart.p - b • (y-A.chart.p)) = b • (x,t)
    rw [← id]
    ext <;> simp only [ArcChart.coords,ArcChart.abscissa,ArcChart.depth,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul,flip,A.normal,B.normal,shear,inner_neg_left,inner_sub_right,
      real_inner_smul_right] <;> ring
  obtain ⟨_,_,left,right,_⟩ := A.ends t ⟨ht.1,ht.2.le⟩
  have cut := (B.ends (b*t) ⟨mul_pos hb ht.1,small.le⟩).2.2.2.2.1
  have l := (cut _ (copy _ left)).1
  rw [mul_neg,neg_le_neg_iff] at l
  exact ⟨l,(cut _ (copy _ right)).2⟩

end Matheron.Contact
