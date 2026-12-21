import BoundaryContact

/-! Construct the shrinking base coordinates at a fixed contact. The
graph and the interior level are unscaled, in the orthonormal frame. -/
open Set MeasureTheory Real Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => EuclideanSpace ℝ (Fin 4)

namespace ArcChart
variable (A : ArcChart)

def pointAt (ξ z : ℝ) : Plane := A.p + ξ • A.e 0 - z • A.e 1

def fromEnd (w h : ℝ) (z : ℝ × ℝ) := A.pointAt (w*z.1-A.q*(h*z.2)) (h*z.2)

theorem coords_fromEnd (w h : ℝ) (z : ℝ × ℝ) : A.coords (A.fromEnd w h z) = (w*z.1,h*z.2) := by
  simp [coords,abscissa,depth,fromEnd,pointAt,inner_sub_right,inner_add_right,
    real_inner_smul_right,A.e.inner_eq_ite]

theorem coords_injective : Function.Injective A.coords := by
  intro u v e
  obtain ⟨a,b⟩ := Prod.mk.inj e
  have eq := A.dist_sq u v
  rw [a,b] at eq
  apply dist_eq_zero.mp
  exact sq_eq_zero_iff.mp (by simpa using eq)

theorem continuous_fromEnd (w h : ℝ) : Continuous (A.fromEnd w h) := by
  unfold fromEnd pointAt
  fun_prop

theorem vertical_interpolation (ξ z u H : ℝ) (hu : 0 ≤ u) (lo : u ≤ z)
    (ph : 0 < H) (hi : 2*z ≤ H) {η : ℝ} (pη : 0 < η) (sm : 2*z ≤ η*H) :
    ∃ t ∈ Icc (0:ℝ) 1, t ≤ η ∧
      A.pointAt ξ z = (1-t) • A.pointAt ξ u + t • A.pointAt ξ H := by
  have pos : 0 < H-u := by linarith
  let t := (z-u)/(H-u)
  have e : t*(H-u) = z-u := div_mul_cancel₀ _ pos.ne'
  refine ⟨t,⟨div_nonneg (sub_nonneg.mpr lo) pos.le,(div_le_one pos).mpr (by linarith)⟩,
    (div_le_iff₀ pos).mpr ?_,?_⟩
  · linarith only [sm,hu,mul_le_mul_of_nonneg_left (show 2*u ≤ H by linarith) pη.le]
  have line : z = (1-t)*u + t*H := by linarith only [e]
  unfold pointAt
  rw [line]
  module

end ArcChart

namespace Tangential
variable {K : Set (Plane × Fibre)} {A : ArcChart} {β : ℝ → ℝ} {w h : ℕ → ℝ}

def endPoint (A : ArcChart) (β : ℝ → ℝ) (ξ : ℝ) := A.pointAt ξ (β ξ)

theorem end_projection {n : Plane} {δ C : ℝ} (S : SideChart (Prod.fst '' K) n δ C)
    (w h : ℕ → ℝ) (j : ℕ) :
    projection K (fun i => S.chart.fromEnd (w i) (h i)) j = S.rescale (h j) (w j) := by
  ext z
  change S.chart.fromEnd (w j) (h j) z ∈ Prod.fst '' K ↔
    (w j*z.1,h j*z.2) ∈ S.chart.coords '' (Prod.fst '' K)
  rw [← S.chart.coords_fromEnd]
  refine ⟨fun h => ⟨_,h,rfl⟩,?_⟩
  rintro ⟨p,hp,e⟩
  exact S.chart.coords_injective e ▸ hp

/-- At small tangential distances ξ the projected body lies above the
graph and contains a point at the common positive depth H. -/
def LocalGraph (K : Set (Plane × Fibre)) (A : ArcChart) (β : ℝ → ℝ) :=
  ∃ H > 0, ∀ᶠ ξ in 𝓝 (0:ℝ), 0 ≤ β ξ ∧ A.pointAt ξ H ∈ Prod.fst '' K ∧
    ∀ z, A.pointAt ξ z ∈ Prod.fst '' K → β ξ ≤ z

theorem LocalGraph.interpolates (graph : LocalGraph K A β)
    (pw : Tendsto w atTop (𝓝[>] 0)) (ph : Tendsto h atTop (𝓝[>] 0))
    (thin : Tendsto (fun j => h j / w j) atTop (𝓝 0)) :
    Interpolates K (endPoint A β) w (fun j => A.fromEnd (w j) (h j))
      (projection K (fun j => A.fromEnd (w j) (h j))) := by
  obtain ⟨H,pH,g⟩ := graph
  obtain ⟨δ,pδ,inside⟩ := Metric.mem_nhds_iff.mp g
  intro M hm η pη
  obtain ⟨nw,wp⟩ := tendsto_nhdsWithin_iff.mp pw
  obtain ⟨nh,hp⟩ := tendsto_nhdsWithin_iff.mp ph
  have t : Tendsto (fun j => |A.q| * (h j / w j)) atTop (𝓝 0) := by
    simpa using thin.const_mul |A.q|
  have r : Tendsto (fun j => 2*M*w j) atTop (𝓝 0) := by simpa using nw.const_mul (2*M)
  have d : Tendsto (fun j => 2*(h j*M)) atTop (𝓝 0) := by
    simpa using (nh.mul_const M).const_mul 2
  filter_upwards [wp,hp,t.eventually (gt_mem_nhds zero_lt_one),
    r.eventually (gt_mem_nhds pδ),d.eventually (gt_mem_nhds pH),
    d.eventually (gt_mem_nhds (mul_pos pη pH))] with j pj hj sj rj dj lj
  change 0 < w j at pj
  change 0 < h j at hj
  let s (y : ℝ) := -(A.q*(h j*y))
  have b (y : ℝ) (hy : y ∈ Icc 0 M) : |s y| ≤ w j*M := by
    change |A.q| * (h j / w j) < 1 at sj
    rw [← mul_div_assoc,div_lt_one pj] at sj
    unfold s
    rw [abs_neg,abs_mul,abs_mul,abs_of_pos hj,abs_of_nonneg hy.1,← mul_assoc]
    exact mul_le_mul sj.le hy.2 hy.1 pj.le
  refine ⟨s,by unfold s; fun_prop,b,?_⟩
  intro z hz
  let ξ := w j*z.1+s z.2
  have mid : ξ ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    refine lt_of_le_of_lt ((abs_add_le _ _).trans ?_) rj
    rw [abs_mul,abs_of_pos pj]
    exact (add_le_add (mul_le_mul_of_nonneg_left (abs_le.mpr hz.1.1) pj.le)
      (b _ hz.1.2)).trans (le_of_eq (by ring))
  obtain ⟨nn,⟨⟨y,v⟩,hy,e⟩,lo⟩ := inside mid
  change y = A.pointAt ξ H at e
  subst y
  have low : β ξ ≤ h j*z.2 := lo _ (by
    change A.pointAt (w j*z.1 + -(A.q*(h j*z.2))) _ ∈ _
    rw [← sub_eq_add_neg]
    exact hz.2)
  have up := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz.1.2.2 hj.le)
    (by norm_num : (0:ℝ) ≤ 2)
  obtain ⟨t,ht,small,eq⟩ := A.vertical_interpolation ξ _ _ H nn low pH
    (up.trans (le_of_lt dj)) pη (up.trans (le_of_lt lj))
  refine ⟨_,v,t,hy,ht,small,?_⟩
  simpa only [ArcChart.fromEnd,endPoint,ξ,s,sub_eq_add_neg] using eq

/-- The constant factor at the contact is included in the fibre
weight. The remaining exponent is linear in the two scaled coordinates. -/
def baseWeight (w h : ℕ → ℝ) (a b : Input → ℂ) (i : Input) (z : Base) :=
  Complex.exp (a i * (w i.1*z.1:ℝ) + b i * (h i.1*z.2:ℝ))

theorem baseWeight_small (ph : ∀ j, 0 < h j) (pw : ∀ j, 0 < w j)
    (nh : Tendsto h atTop (𝓝 0)) (nw : Tendsto w atTop (𝓝 0))
    {a b : Input → ℂ} (bd : ∀ y, ∃ B, ∀ᶠ i in near y, ‖a i‖ ≤ B ∧ ‖b i‖ ≤ B)
    (y : Point) (M : ℝ) (_hm : 0 < M) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in near y, ∀ z ∈ box M, ‖baseWeight w h a b i z - 1‖ ≤ ε := by
  obtain ⟨B,hB⟩ := bd y
  obtain ⟨δ,pδ,small⟩ := Metric.continuousAt_iff.mp
    (Complex.continuous_exp.continuousAt (x := 0)) ε he
  have t : Tendsto (fun j => B*(w j*M)+B*(h j*M)) atTop (𝓝 0) := by
    simpa using ((nw.mul_const M).const_mul B).add ((nh.mul_const M).const_mul B)
  have f : Tendsto Prod.fst (near y) atTop := tendsto_fst
  filter_upwards [hB,f.eventually (t.eventually (gt_mem_nhds pδ))] with i hi ti
  intro z hz
  have piece (a : ℂ) (ha : ‖a‖ ≤ B) (r : ℝ) (pr : 0 < r) (u : ℝ) (hu : |u| ≤ M) :
      ‖a * (r*u:ℝ)‖ ≤ B*(r*M) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos pr]
    exact mul_le_mul ha (mul_le_mul_of_nonneg_left hu pr.le)
      (by positivity) ((norm_nonneg _).trans ha)
  have e := (norm_add_le _ _).trans (add_le_add
    (piece (a i) hi.1 (w i.1) (pw i.1) z.1 (abs_le.mpr hz.1))
    (piece (b i) hi.2 (h i.1) (ph i.1) z.2 (by rw [abs_of_nonneg hz.2.1]; exact hz.2.2)))
  have l := small (show dist (a i * (w i.1*z.1:ℝ) + b i * (h i.1*z.2:ℝ)) 0 < δ by
    rw [dist_zero_right]
    exact e.trans_lt ti)
  simpa only [baseWeight,dist_eq_norm,Complex.exp_zero] using l.le

/-- A fixed normal. All the changes of coordinates in the trace are
constructed from the chord chart and the two positive scales. -/
theorem SectionLimit.of_graph (k : IsCompact K) (cv : Convex ℝ K)
    (base : Body (Prod.fst '' K)) {n : Plane} {δ C : ℝ} (pδ : 0 < δ)
    (S : SideChart (Prod.fst '' K) n δ C)
    (graph : LocalGraph K S.chart β) (cb : ContinuousAt β 0) (b₀ : β 0 = 0)
    (mean : BoundaryMean (boundaryError K S.chart.p (endPoint S.chart β)))
    (ph : ∀ j, 0 < h j) (pw : ∀ j, 0 < w j)
    (nh : Tendsto h atTop (𝓝 0)) (nw : Tendsto w atTop (𝓝 0))
    (thin : Tendsto (fun j => h j / w j) atTop (𝓝 0))
    (d : ChordSides) (lim : ∀ r > 0,
      Tendsto (fun j => S.left (h j*r)/w j) atTop (𝓝 (d.left r)) ∧
      Tendsto (fun j => S.right (h j*r)/w j) atTop (𝓝 (d.right r)))
    {g : Fibre → ℂ} (weight : Continuous g) {a b : Input → ℂ}
    (bd : ∀ y, ∃ B, ∀ᶠ i in near y, ‖a i‖ ≤ B ∧ ‖b i‖ ≤ B) :
    SectionLimit d (fun i z => baseWeight w h a b i z *
      ∫ v in sec4 K (S.chart.fromEnd (w i.1) (h i.1) z), g v)
      (∫ v in sec4 K S.chart.p, g v) := by
  have c : ContinuousAt (endPoint S.chart β) 0 := by
    unfold endPoint ArcChart.pointAt
    fun_prop
  have p : endPoint S.chart β 0 = S.chart.p := by simp [endPoint,ArcChart.pointAt,b₀]
  have hw : Tendsto w atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨nw,Eventually.of_forall pw⟩
  have hh : Tendsto h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨nh,Eventually.of_forall ph⟩
  have reg : RegionLimit (projection K (fun j => S.chart.fromEnd (w j) (h j))) d := by
    rw [funext (end_projection S w h)]
    exact SideChart.region_limit (n := fun _ => n) base pδ (fun _ => S) ph pw nh d lim
  rw [← p] at mean ⊢
  exact SectionLimit.of_boundary k cv c mean hw (fun j =>
    (S.chart.continuous_fromEnd (w j) (h j)).measurable) reg
    (graph.interpolates hw hh thin) weight (by intro i; unfold baseWeight; fun_prop)
    (baseWeight_small ph pw nh nw bd)

end Tangential
end Matheron.Contact
