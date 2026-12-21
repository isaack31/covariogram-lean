import PlanarLimits
import Mathlib.Tactic.Choose

/-! Both sides of a chord are measured in a single chart for all
depths. The axis may pass through any second point of the body at
sufficient depth, including the opposite contact. -/
open Set Filter MeasureTheory Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Matheron.Contact
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

structure SideChart (K : Set Plane) (n : Plane) (δ C : ℝ) where
  chart : ArcChart
  normal : chart.e 1 = n
  pole : chart.p ∈ K
  shear : |chart.q| ≤ C
  depth : ∀ y, chart.depth y = supportValue K 0 n - ⟪n,y⟫
  left : ℝ → ℝ
  right : ℝ → ℝ
  lc : ConcaveOn ℝ (Ioc 0 δ) left
  rc : ConcaveOn ℝ (Ioc 0 δ) right
  ends : ∀ t ∈ Ioc 0 δ, 0 ≤ left t ∧ 0 ≤ right t ∧
    (-left t,t) ∈ chart.coords '' K ∧ (right t,t) ∈ chart.coords '' K ∧
    (∀ x, (x,t) ∈ chart.coords '' K → -left t ≤ x ∧ x ≤ right t) ∧
    left t + right t = chordDiameter K n t

theorem sides_on_axis {K : Set Plane} (hK : Body K) {n c : Plane} {ρ C : ℝ} (pρ : 0 < ρ)
    (A : ArcChart) (axis : A.e 1 = n) (hp : A.p ∈ K) (inside : c ∈ K)
    (mid : A.abscissa c = 0) (large : ρ ≤ A.depth c) (shear : |A.q| ≤ C)
    (depth : ∀ y, A.depth y = supportValue K 0 n - ⟪n,y⟫) :
    ∃ B : SideChart K n (ρ/2) C, B.chart = A := by
  have top : (0,0) ∈ A.coords '' K := ⟨_,hp,A.origin⟩
  have ctr : (0,A.depth c) ∈ A.coords '' K := ⟨_,inside,by rw [ArcChart.coords,mid]⟩
  have cv := A.image_convex hK.convex
  have deep (t : ℝ) (ht : t ∈ Ioc 0 (ρ/2)) : 2*t ≤ A.depth c := by linarith [ht.2]
  have ends (t : ℝ) (ht : t ∈ Ioc 0 (ρ/2)) :=
    chord_ends (hK.compact.image A.continuous_coords) cv top ctr ht.1 (deep t ht)
  choose! U L h using ends
  refine ⟨⟨A,axis,hp,shear,depth,L,U,⟨convex_Ioc _ _,?_⟩,
    ⟨convex_Ioc _ _,?_⟩,?_⟩,rfl⟩
  · intro x hx y hy a b ha hb eq
    have hz : a*x+b*y ∈ Ioc 0 (ρ/2) := convex_Ioc (𝕜 := ℝ) _ _ hx hy ha hb eq
    have lo := ((h (a*x+b*y) hz).2.2.1 (a*(-L x)+b*(-L y))
      (cv (h x hx).2.1 (h y hy).2.1 ha hb eq)).1
    simp only [smul_eq_mul]
    linarith only [lo]
  · intro x hx y hy a b ha hb eq
    have hz : a*x+b*y ∈ Ioc 0 (ρ/2) := convex_Ioc (𝕜 := ℝ) _ _ hx hy ha hb eq
    exact ((h (a*x+b*y) hz).2.2.1 (a*U x+b*U y) (cv (h x hx).1 (h y hy).1 ha hb eq)).2
  · intro t ht
    have pc := pρ.trans_le large
    have zero : ((0:ℝ),t) ∈ A.coords '' K := by
      have mem := cv top ctr (sub_nonneg.mpr ((div_le_one pc).mpr (by linarith [deep t ht] :
        t ≤ A.depth c))) (div_pos ht.1 pc).le (sub_add_cancel 1 (t/A.depth c))
      simpa [smul_eq_mul,div_mul_cancel₀ _ pc.ne'] using mem
    obtain ⟨u,l,bd,e⟩ := h t ht
    refine ⟨neg_nonpos.mp (bd 0 zero).1,(bd 0 zero).2,l,u,bd,?_⟩
    have id : chordDiameter K n t = diam (A.chord K t) := by
      simp only [chordDiameter,ArcChart.chord,depth]
    rw [id,A.chord_diameter hK.compact hK.convex hp inside mid ht.1 (deep t ht),e,add_comm]

theorem side_charts {K : Set Plane} (hK : Body K) :
    ∃ δ C : ℝ, 0 < δ ∧ ∀ n : Plane, ‖n‖ = 1 → Nonempty (SideChart K n δ C) := by
  obtain ⟨c,hc⟩ := hK.full
  obtain ⟨ρ,pρ,ins⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp hc)
  obtain ⟨R,out⟩ := hK.compact.isBounded.subset_closedBall c
  refine ⟨ρ/2,R/ρ,half_pos pρ,fun n hn => ?_⟩
  obtain ⟨A,axis,hp,mid,large,shear,depth⟩ := centered_chart hK hn pρ ins out
  have inside := interior_subset hc
  obtain ⟨B,_⟩ := sides_on_axis hK pρ A axis hp inside mid large ((le_div_iff₀ pρ).mpr shear) depth
  exact ⟨B⟩

end Matheron.Contact
