import DivideCircle
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Division through a moving analytic factor, including at a multiple
zero. A bound on the products alone controls the quotients on the
chosen circles. Schwarz's lemma propagates it to neighbourhoods. -/
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Matheron.Boundary
variable {F : ℝ → ℂ → ℂ}

private theorem analytic_rims {f : ℂ → ℂ}
    (an : ∀ᶠ t in atTop, Differentiable ℂ (F t))
    (lim : ∀ w, Tendsto (fun t => F t w) atTop (𝓝 (f w)))
    (bd : ∀ w : ℂ, ∃ r > (0:ℝ), ∃ M : ℝ, ∀ᶠ t in atTop, ∀ z ∈ sphere w r, ‖F t z‖ ≤ M) :
    TendstoLocallyUniformly F f atTop ∧ AnalyticOnNhd ℂ f univ := by
  suffices loc : TendstoLocallyUniformly F f atTop from
    ⟨loc,((tendstoLocallyUniformlyOn_univ.mpr loc).differentiableOn
      (an.mono fun _ h => h.differentiableOn) isOpen_univ).analyticOnNhd isOpen_univ⟩
  apply Metric.tendstoLocallyUniformly_iff.mpr
  intro ε he w
  obtain ⟨r,hr,M,rim⟩ := bd w
  let L := (M+M)/r
  have lip : ∀ᶠ t in atTop, ∀ z ∈ ball w r, dist (F t z) (F t w) ≤ L*dist z w := by
    filter_upwards [an,rim] with t dt ht
    have bound (z) (hz : z ∈ ball w r) : ‖F t z‖ ≤ M := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball dt.diffContOnCl ?_ (subset_closure hz)
      rwa [frontier_ball _ hr.ne']
    have maps : MapsTo (F t) (ball w r) (closedBall (F t w) (M+M)) := by
      intro z hz
      rw [mem_closedBall,dist_eq_norm]
      exact (norm_sub_le _ _).trans (add_le_add (bound z hz) (bound w (mem_ball_self hr)))
    exact fun _ hz => Complex.dist_le_div_mul_dist_of_mapsTo_ball dt.differentiableOn maps hz
  have near : ∀ᶠ z in 𝓝 w, L*dist z w < ε/3 := by
    have c : Continuous (fun z : ℂ => L*dist z w) := by fun_prop
    exact (c.tendsto w).eventually (gt_mem_nhds (by simpa using div_pos he (by norm_num : (0:ℝ)<3)))
  refine ⟨ball w r ∩ {z | L*dist z w < ε/3},inter_mem (ball_mem_nhds w hr) near,?_⟩
  filter_upwards [lip,Metric.tendsto_nhds.mp (lim w) (ε/3) (by positivity)] with t ht small z hz
  have low := le_of_tendsto ((lim z).dist (lim w)) (lip.mono fun _ h => h z hz.1)
  have short : L*dist z w < ε/3 := hz.2
  refine (dist_triangle4 _ (f w) (F t w) _).trans_lt ?_
  rw [dist_comm (f w),dist_comm (F t w) (F t z)]
  linarith only [low,small,ht z hz.1,short]

theorem entire_quotient_limit {q : ℝ → ℝ} (lq : Tendsto q atTop (𝓝 0))
    {H : ℝ × ℂ → ℂ} {M : ℝ → ℂ → ℂ} {Z : ℂ → ℂ}
    (c : Continuous H) (an : AnalyticOnNhd ℂ (fun z => H (0,z)) univ)
    (nz : ∃ z, H (0,z) ≠ 0) (af : ∀ᶠ t in atTop, Differentiable ℂ (F t))
    (eq : ∀ᶠ t in atTop, ∀ z, M t z = H (q t,z) * F t z)
    (bd : ∀ w : ℂ, ∀ r : ℝ, 0 < r → ∃ B, ∀ z ∈ sphere w r, ∀ t, ‖M t z‖ ≤ B)
    (lim : ∀ z, Tendsto (fun t => M t z) atTop (𝓝 (Z z))) :
    ∃ f, TendstoLocallyUniformly F f atTop ∧ AnalyticOnNhd ℂ f univ ∧
      ∀ z, Tendsto (fun t => F t z) atTop (𝓝 (f z)) ∧ Z z = H (0,z)*f z := by
  have atPt (w : ℂ) : ∃ a : ℂ, Tendsto (fun t => F t w) atTop (𝓝 a) := by
    obtain ⟨r,hr,b,hb,good⟩ := Liu.uniform_circle c an nz w
    exact ⟨_,quotient_limit lq c hr hb good af eq (bd w r hr) lim⟩
  choose f hf using atPt
  have rims (w : ℂ) : ∃ r > (0:ℝ), ∃ N : ℝ, ∀ᶠ t in atTop, ∀ z ∈ sphere w r, ‖F t z‖ ≤ N := by
    obtain ⟨r,hr,b,hb,good⟩ := Liu.uniform_circle c an nz w
    exact ⟨r,hr,quotient_rim_bound lq hb good eq (bd w r hr)⟩
  obtain ⟨loc,entire⟩ := analytic_rims af hf rims
  refine ⟨f,loc,entire,fun z => ⟨hf z,?_⟩⟩
  have den := (c.tendsto (0,z)).comp (lq.prodMk_nhds (tendsto_const_nhds (x := z)))
  exact tendsto_nhds_unique (lim z) ((den.mul (hf z)).congr' (eq.mono fun t e => (e z).symm))

end Matheron.Boundary
