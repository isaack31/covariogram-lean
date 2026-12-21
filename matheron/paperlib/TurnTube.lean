import SineTurns
import GridPivot

/-! Detours along a regular line of a separated limit. A fixed transverse
disk works on the whole compact path. Only counts of the original
factors are transported. -/
open Set Filter Metric Matheron.Contact Matheron.Boundary
open scoped Topology
noncomputable section
namespace Matheron.DoubleTilt.Turn

variable {F G : ℂ → ℂ → ℂ} {d x y : ℂ} {r : ℝ} {K : Set ℂ}

def Clear (F : ℂ → ℂ → ℂ) (x d : ℂ) (r : ℝ) : Prop :=
  ∀ z ∈ closedBall d r, F x z ≠ 0

private theorem clear_of_count (hr : 0 < r) (ct : Continuous (Function.uncurry F))
    (an : ∀ v, Differentiable ℂ (F v)) (conn : IsPreconnected K)
    (free : ∀ v ∈ K, ∀ u ∈ sphere d r, F v u ≠ 0)
    (hx : x ∈ K) (hy : y ∈ K) (clear : Clear F x d r) : Clear F y d r := by
  let f := fun v z => F v (z+d)
  have c : Continuous (Function.uncurry f) :=
    ct.comp (show Continuous (fun p : ℂ × ℂ => (p.1,p.2+d)) by fun_prop)
  have a (v) : Differentiable ℂ (f v) := (an v).comp (differentiable_id.add_const d)
  have bd (v) (hv : v ∈ K) (z : ℂ) (hz : z ∈ sphere (0:ℂ) r) : f v z ≠ 0 := by
    exact free v hv _ (by simpa [mem_sphere,dist_eq_norm] using hz)
  have zero : count (f x) r = 0 := by
    apply finsum_mem_eq_zero_of_forall_eq_zero
    intro z hz
    have ne : f x z ≠ 0 := clear _ (by
      simpa [mem_closedBall,dist_eq_norm] using ball_subset_closedBall hz)
    simp [analyticOrderNatAt,analyticOrderAt_eq_zero.mpr (Or.inr ne)]
  have eq := count_connected conn c a bd hy hx
  intro z hz
  have ne := no_root (a y) hr (bd y hy) (eq.trans zero) (z-d)
    (by simpa [mem_closedBall,dist_eq_norm] using hz)
  simpa only [f,sub_add_cancel] using ne

private theorem detour {P : ℂ → ℂ} (an : Differentiable ℂ P) (nx : P x ≠ 0) (ny : P y ≠ 0) :
    ∃ K : Set ℂ, IsCompact K ∧ IsPreconnected K ∧ x ∈ K ∧ y ∈ K ∧ ∀ z ∈ K, P z ≠ 0 := by
  have dim : 1 < Module.rank ℝ ℂ := Module.one_lt_rank_of_one_lt_finrank
    (by rw [Complex.finrank_real_complex]; decide)
  have paths := (grid_countable an ⟨x,nx⟩).isPathConnected_compl_of_one_lt_rank dim
  obtain ⟨γ,inside⟩ := paths.joinedIn x nx y ny
  refine ⟨range γ,isCompact_range γ.continuous,(isPreconnected_range γ.continuous),
    ⟨0,γ.source⟩,⟨1,γ.target⟩,?_⟩
  rintro _ ⟨t,rfl⟩
  exact inside t

theorem transfer {A B : ℕ → ℂ → ℂ → ℂ} {P Q : ℂ → ℂ}
    (ca : ∀ n, Continuous (Function.uncurry (A n))) (cb : ∀ n, Continuous (Function.uncurry (B n)))
    (da : ∀ n v, Differentiable ℂ (A n v)) (db : ∀ n v, Differentiable ℂ (B n v))
    (lim : TendstoLocallyUniformly (fun n => Function.uncurry (A n * B n))
      (fun p => P p.1 * Q p.2) atTop)
    (ap : Differentiable ℂ P) (cq : Continuous Q) (nx : P x ≠ 0) (ny : P y ≠ 0)
    (hd : Q d = 0) (hr : 0 < r) (rim : ∀ z ∈ sphere d r, Q z ≠ 0) :
    ∀ᶠ n in atTop, (Clear (A n) x d r → Clear (A n) y d r) ∧
      (Clear (B n) x d r → Clear (B n) y d r) ∧ ¬ (Clear (A n) y d r ∧ Clear (B n) y d r) := by
  obtain ⟨S,ks,con,sx,sy,live⟩ := detour ap nx ny
  let H := fun p : ℂ × ℂ => P p.1 * Q p.2
  have cont : Continuous H := (ap.continuous.comp continuous_fst).mul (cq.comp continuous_snd)
  have edge : (d+r:ℂ) ∈ sphere d r := by simp [abs_of_pos hr]
  obtain ⟨⟨t,z⟩,⟨ht,hz⟩,lo⟩ := (ks.prod (isCompact_sphere d r)).exists_isMinOn
    ⟨(x,d+r),sx,edge⟩ cont.norm.continuousOn
  let m := ‖H (t,z)‖
  have pos : 0 < m := norm_pos_iff.mpr (mul_ne_zero (live t ht) (rim z hz))
  have conv := tendstoLocallyUniformly_iff_forall_isCompact.mp lim _
    (ks.prod (isCompact_closedBall d r))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp conv (m/4) (by positivity)] with n hn
  have low (v : ℂ) (hv : v ∈ S) (u : ℂ) (hu : u ∈ sphere d r) :
      3*m/4 < ‖A n v u * B n v u‖ := by
    have test := hn (v,u) ⟨hv,sphere_subset_closedBall hu⟩
    change dist (H (v,u)) (A n v u * B n v u) < m/4 at test
    rw [dist_eq_norm] at test
    have le : m ≤ ‖H (v,u)‖ := lo (show (v,u) ∈ S ×ˢ sphere d r from ⟨hv,hu⟩)
    linarith [(norm_sub_norm_le _ _).trans_lt test]
  have free (v : ℂ) (hv : v ∈ S) (u : ℂ) (hu : u ∈ sphere d r) : A n v u * B n v u ≠ 0 :=
    norm_pos_iff.mp (lt_trans (by positivity) (low v hv u hu))
  refine ⟨clear_of_count hr (ca n) (da n) con
    (fun v hv u hu e => free v hv u hu (mul_eq_zero_of_left e _)) sx sy,
    clear_of_count hr (cb n) (db n) con
    (fun v hv u hu e => free v hv u hu (mul_eq_zero_of_right _ e)) sx sy,?_⟩
  have center := hn (y,d) ⟨sy,mem_closedBall_self hr.le⟩
  change dist (P y * Q d) (A n y d * B n y d) < m/4 at center
  rw [hd,mul_zero,dist_zero_left] at center
  obtain ⟨u,hu,hit⟩ := disk_zero hr.ne' ((da n y).mul (db n y)) (mem_closedBall_self hr.le)
    (fun w hw => show 2 * ‖A n y d * B n y d‖ < ‖A n y w * B n y w‖ by linarith [low y sy w hw])
  exact fun h => mul_ne_zero (h.1 u hu) (h.2 u hu) hit

end Matheron.DoubleTilt.Turn
