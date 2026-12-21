import HalfChords
import FullChords

/-! The two ends use opposite frames and one shear. This fixes the
constant tangent phase before any rescaling of the chords. -/
open Set MeasureTheory Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem opposite_charts {K : Set Plane} (k : Body K) :
    ∃ δ C : ℝ, 0 < δ ∧ ∀ n : Plane, ‖n‖ = 1 →
      ∃ (A : SideChart K n δ C) (B : SideChart K (-n) δ C),
        A.chart.q = B.chart.q ∧ B.chart.e 0 = -A.chart.e 0 ∧
        A.chart.abscissa B.chart.p = 0 ∧ B.chart.abscissa A.chart.p = 0 ∧
        ∀ y, B.chart.abscissa y = -A.chart.abscissa y ∧
          B.chart.depth y = normalWidth K n - A.chart.depth y ∧
          A.chart.coords (A.chart.p+B.chart.p-y) = B.chart.coords y := by
  obtain ⟨c,hc⟩ := k.full
  obtain ⟨ρ,pρ,ins⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp hc)
  obtain ⟨R,out⟩ := k.compact.isBounded.subset_closedBall c
  refine ⟨ρ/2,diam K/ρ,half_pos pρ,fun n hn => ?_⟩
  obtain ⟨U,_,_,_,large,_,depth⟩ := centered_chart k hn pρ ins out
  rw [depth] at large
  let W := normalWidth K n
  have far : ρ ≤ W := large.trans (level_range k (interior_subset hc) n).2
  have pw := pρ.trans_le far
  obtain ⟨e,he⟩ := frame_of_normal n hn
  obtain ⟨p,hp,ep,_⟩ := k.max_support 0 n
  obtain ⟨q,hq,eq,_⟩ := k.max_support 0 (-n)
  simp only [sub_zero,inner_neg_left] at ep eq
  have id : W = ⟪n,p⟫ - ⟪n,q⟫ := by
    unfold W normalWidth
    rw [ep,eq,sub_eq_add_neg]
  let s := -⟪e 0,q-p⟫/W
  have bd : |s| ≤ diam K/ρ := by
    have d : |⟪e 0,q-p⟫| ≤ diam K := (abs_real_inner_le_norm _ _).trans (by
      rw [e.norm_eq_one,one_mul,← dist_eq_norm]
      exact dist_le_diam_of_mem k.compact.isBounded hq hp)
    unfold s
    rw [abs_div,abs_neg,abs_of_pos pw]
    exact (div_le_div_iff₀ pw pρ).mpr (mul_le_mul d far pρ.le diam_nonneg)
  let A : ArcChart := ⟨e,p,s⟩
  let B : ArcChart := ⟨e.map (LinearIsometryEquiv.neg ℝ),q,s⟩
  have neg (i : Fin 2) : B.e i = -e i := by
    change (e.map (LinearIsometryEquiv.neg ℝ)) i = _
    rw [OrthonormalBasis.map_apply]
    rfl
  have top (y : Plane) : A.depth y = supportValue K 0 n - ⟪n,y⟫ := by
    change ⟪e 1,p-y⟫ = _
    rw [he,inner_sub_right,ep]
  have bot (y : Plane) : B.depth y = supportValue K 0 (-n) - ⟪-n,y⟫ := by
    rw [ArcChart.depth,neg,he,inner_sub_right,inner_neg_left,eq]
  have da : A.depth q = W := by rw [top,ep,id]
  have db : B.depth p = W := by rw [bot,eq,inner_neg_left,id]; ring
  have pa : A.abscissa q = 0 := by
    rw [ArcChart.abscissa,da]
    exact (show ⟪e 0,q-p⟫ + (-⟪e 0,q-p⟫/W)*W = 0 by
      rw [div_mul_cancel₀ _ pw.ne',add_neg_cancel])
  have pb : B.abscissa p = 0 := by
    rw [ArcChart.abscissa,neg,db,inner_neg_left,← inner_neg_right,neg_sub]
    rw [ArcChart.abscissa,da] at pa
    exact pa
  obtain ⟨a,ea⟩ := sides_on_axis k pρ A he hp hq pa (da.symm ▸ far) bd top
  obtain ⟨b,eb⟩ := sides_on_axis k pρ B (by rw [neg,he]) hq hp pb (db.symm ▸ far) bd bot
  refine ⟨a,b,?_⟩
  rw [ea,eb]
  refine ⟨rfl,neg 0,pa,pb,fun y => ?_⟩
  have sum : B.depth y = W-A.depth y := by rw [bot,eq,inner_neg_left,id,top,ep]; ring
  refine ⟨?_,sum,?_⟩
  · rw [ArcChart.abscissa,ArcChart.abscissa,neg,inner_neg_left,sum]
    rw [ArcChart.abscissa,da] at pa
    change ⟪e 0,q-p⟫ + s*W = 0 at pa
    change -⟪e 0,y-q⟫ + s*(W-A.depth y) = -(⟪e 0,y-p⟫ + s*A.depth y)
    simp only [inner_sub_right] at pa ⊢
    linarith only [pa]
  simp only [ArcChart.coords,ArcChart.abscissa,ArcChart.depth,neg,inner_neg_left,
    inner_add_right,inner_sub_right]
  dsimp only [A,B]
  congr 1 <;> ring

end Matheron.Contact
