import ScaleWindow
import DensePatch
import EscapingBands

/-! Localize a zero sequence at one fixed real centre. A countable
family of closed sets carries all uniform exclusions, and any one of
positive measure would itself support the comparison argument. -/
open Set MeasureTheory Metric Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [MeasurableSpace D] [BorelSpace D] {μ : Measure D} [IsFiniteMeasure μ]

theorem AngularPatch.thin (P : AngularPatch μ) {F : Set D}
    (sub : F ⊆ P.start) (k : IsCompact F) (mass : μ F ≠ 0) :
    ∃ Q : AngularPatch μ, Q.F = F ∧ Q.x = P.x := by
  obtain ⟨S,δ,inc,ks,ms,pos,share⟩ := compact_share μ F k mass
  have inside := inc.trans sub
  refine ⟨{
    F := F
    start := S
    sub := inc
    compact := ks
    mass := ms
    atom := fun u hu => P.atom u (inside hu)
    x := P.x
    loc := P.loc
    cont := P.cont.mono inside
    inv := fun u hu => P.inv u (inside hu)
    dist_le := fun u hu => P.dist_le u (inside hu)
    chart := fun u hu v hv => P.chart u (P.sub (sub hu)) v (P.sub (sub hv))
    δ := min δ P.δ
    c := P.c
    radius := lt_min pos P.radius
    density := P.density
    lower := fun u hu r hr rd => P.lower u (inside hu) r hr (lt_min_iff.mp rd).2
    open_loss := fun u hu r hr rd => (share u hu r hr (lt_min_iff.mp rd).1).1
    closed_share := fun u hu r hr rd => (share u hu r hr (lt_min_iff.mp rd).1).2
  },rfl,rfl⟩

end Matheron.Contact

namespace Matheron.Liu
open Matheron.Contact
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "V" => (E →L[ℝ] ℂ)
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [MeasurableSpace D] [BorelSpace D] {μ : Measure D} [IsFiniteMeasure μ]

private def clearAt (P : AngularPatch μ) (g : V → ℂ) (v l r : V)
    (K R : ℝ) (j : ℕ) (y : D) : Prop :=
  ∀ s : ℝ, j ≤ s → (∀ᶠ u in 𝓝 y, GoodScale μ (512*K) R u s) →
    ∀ t : ℝ, |t-s| ≤ 1 → ∀ z ∈ ball (P.x y : ℂ) (radiusAt (1/((j:ℝ)+1)) t),
    ∀ w ∈ sphere (0:ℂ) (Real.exp t), g (v + w • (l + z • r)) ≠ 0

omit [NormedSpace ℝ D] [FiniteDimensional ℝ D] [BorelSpace D] [IsFiniteMeasure μ] in
private theorem clear_compact (P : AngularPatch μ) (g : V → ℂ) (v l r : V)
    (K R : ℝ) (j : ℕ) :
    IsCompact {y ∈ P.start | clearAt P g v l r K R j y} := by
  let S := {y ∈ P.start | clearAt P g v l r K R j y}
  have sub : S ⊆ P.start := fun _ h => h.1
  refine P.compact.of_isClosed_subset (isClosed_of_closure_subset ?_) sub
  intro y hy
  have mem := closure_minimal sub P.compact.isClosed hy
  refine ⟨mem,fun s hs good t ht z hz w hw => ?_⟩
  have : (𝓝[S] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hy
  have close : Tendsto (fun u => (P.x u : ℂ)) (𝓝[S] y) (𝓝 (P.x y : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp ((P.cont y mem).mono sub)
  have small : ∀ᶠ u in 𝓝[S] y, z ∈ ball (P.x u : ℂ) (radiusAt (1/((j:ℝ)+1)) t) :=
    (tendsto_const_nhds.dist close).eventually (gt_mem_nhds (mem_ball.mp hz))
  have near : ∀ᶠ u in 𝓝[S] y, u ∈ S := self_mem_nhdsWithin
  obtain ⟨u,hu,ok,hz'⟩ := (near.and
    ((good.eventually_nhds.filter_mono nhdsWithin_le_nhds).and small)).exists
  exact hu.2 s hs ok t ht z hz' w hw

private theorem clear_null {g : V → ℂ} {v l r : V} (P : AngularPatch μ) (bad : ¬ ClearPatch g v l r)
    {K R : ℝ} (hk : max 131072 (Real.exp 1) ≤ K) (hr : 2 ≤ R) (j : ℕ) :
    μ {y ∈ P.start | clearAt P g v l r K R j y} = 0 := by
  by_contra mass
  obtain ⟨Q,hq,hx⟩ := P.thin (F := {y ∈ P.start | clearAt P g v l r K R j y})
    (fun _ h => h.1) (clear_compact P g v l r K R j) mass
  let ε := 1/((j:ℝ)+1)
  have he : 0 < ε := by unfold ε; positivity
  have le : ε ≤ 1 := (div_le_one (by positivity : 0 < (j:ℝ)+1)).mpr (by simp)
  apply bad
  refine ⟨D,inferInstance,inferInstance,inferInstance,μ,inferInstance,Q,K,2*R,ε/2,(j:ℝ),hk,by linarith,half_pos he,by linarith,?_⟩
  intro y hy s hs good t ht z hz
  rw [hq] at hy
  rw [hx] at hz
  apply hy.2 s hs (good.nearby ((show (1:ℝ) ≤ 131072 by norm_num).trans
    ((le_max_left _ _).trans hk)) hr) t ht z
  exact closedBall_subset_ball (mul_lt_mul_of_pos_right (half_lt_self he) (Real.exp_pos _)) hz

/-- Almost every centre works for the entire prescribed sequence of shifts,
including constant sequences. The exceptional set is a countable union. -/
theorem fixed_centre_zeros {g : V → ℂ} {l r : V} (P : AngularPatch μ)
    {u : ℕ → V} (bad : ∀ j, ¬ ClearPatch g (u j) l r)
    {K R : ℝ} (hk : max 131072 (Real.exp 1) ≤ K) (hr : 2 ≤ R) :
    ∀ᵐ y ∂μ.restrict P.start, ∃ (s t : ℕ → ℝ) (w δ : ℕ → ℂ),
      Tendsto δ atTop (𝓝 0) ∧ Tendsto (fun j => ‖w j‖) atTop atTop ∧
      ∀ j : ℕ, (j:ℝ) ≤ s j ∧ GoodScale μ (512*K) R y (s j) ∧ |t j - s j| ≤ 1 ∧
        w j ∈ sphere (0:ℂ) (Real.exp (t j)) ∧
        g (w j • (l + (P.x y:ℂ) • r) + u j + δ j • r) = 0 := by
  have away (j : ℕ) : ∀ᵐ y ∂μ, y ∉ {y ∈ P.start | clearAt P g (u j) l r K R j y} := by
    rw [ae_iff]
    simpa only [not_not,mem_ofPred_eq] using clear_null P (bad j) hk hr j
  filter_upwards [ae_restrict_mem P.compact.measurableSet,
    ae_restrict_of_ae (ae_all_iff.mpr away)] with y hy out
  let e (j : ℕ) := 1/((j:ℝ)+1)
  have zeros (j : ℕ) : ∃ s : ℝ, (j:ℝ) ≤ s ∧ GoodScale μ (512*K) R y s ∧
      ∃ t : ℝ, |t-s| ≤ 1 ∧ ∃ w ∈ sphere (0:ℂ) (Real.exp t),
        ∃ δ : ℂ, ‖δ‖ ≤ e j ∧ g (w • (l + (P.x y:ℂ) • r) + u j + δ • r) = 0 := by
    by_contra! h
    apply out j
    refine ⟨hy,fun s hs good t ht z hz w hw => ?_⟩
    obtain ⟨δ,bd,eq⟩ := angular_offset (l := l) (r := r) (v := u j) (ball_subset_closedBall hz) hw
    rw [eq]
    exact h s hs good.self_of_nhds t ht w hw δ bd
  choose s hs good t ht w hw δ bd hz using zeros
  exact ⟨s,t,w,δ,squeeze_zero_norm' (.of_forall bd) tendsto_one_div_add_atTop_nhds_zero_nat,
    radii_atTop hs ht hw,fun j => ⟨hs j,good j,ht j,hw j,hz j⟩⟩

end Matheron.Liu
