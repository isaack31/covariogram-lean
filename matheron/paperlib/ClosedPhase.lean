import PowerGrowth
import CenteredSublevels

/-! Obtain supporting points from closed sublevels and a superlinear
lower bound. The effective domain need not be closed or bounded. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact

/-- A real-valued representative of the phase on its effective domain.
Values of the measurable extension outside the domain play no role. -/
structure ClosedPhase (J : Set ℝ) (φ : ℝ → ℝ) : Prop where
  live : J.Nontrivial
  measurable : Measurable φ
  convex : ConvexOn ℝ J φ
  closed : ∀ r : ℝ, IsClosed {u | u ∈ J ∧ φ u ≤ r}
  growth : PowerGrowth J φ

namespace ClosedPhase
variable {J : Set ℝ} {φ : ℝ → ℝ} (p : ClosedPhase J φ)
include p

theorem closed_tilt (s r : ℝ) : IsClosed {x | x ∈ J ∧ φ x - s*x ≤ r} := by
  apply isClosed_iff_frequently.mpr
  intro x hx
  have aux (ε : ℝ) (hε : 0 < ε) : x ∈ J ∧ φ x ≤ r + s*x + ε := by
    have e : ∀ᶠ y in 𝓝 x, s*y < s*x + ε :=
      (continuous_const.mul continuous_id).continuousAt.eventually
        (gt_mem_nhds (lt_add_of_pos_right _ hε))
    exact isClosed_iff_frequently.mp (p.closed _) x ((hx.and_eventually e).mono
      fun y h => ⟨h.1.1,by linarith only [h.1.2,h.2]⟩)
  exact ⟨(aux 1 one_pos).1,sub_le_iff_le_add.mpr
    (le_of_forall_pos_le_add fun ε hε => (aux ε hε).2)⟩

theorem minimizer (s : ℝ) : ∃ c ∈ J, ∀ x ∈ J, s * (x-c) ≤ φ x - φ c := by
  obtain ⟨y,hy⟩ := p.live.nonempty
  let f (x : ℝ) := φ x - s*x
  let K := {x | x ∈ J ∧ f x ≤ f y}
  have yK : y ∈ K := ⟨hy,le_rfl⟩
  obtain ⟨C,m,b⟩ := p.growth.bound y
  let B := C * (max 1 |s|)^m
  have sub : K ⊆ Icc (-B) B := fun x hx =>
    abs_le.mp (b _ (le_max_left _ _) s (le_max_right _ _) x hx.1 hx.2)
  have comp : IsCompact K := isCompact_Icc.of_isClosed_subset (p.closed_tilt s (f y)) sub
  have lsc : LowerSemicontinuousOn f K := by
    intro x hx z hz
    have free : x ∈ {u | u ∈ J ∧ φ u - s*u ≤ z}ᶜ := fun h => hz.not_ge h.2
    have near := (p.closed_tilt s z).isOpen_compl.mem_nhds free
    filter_upwards [mem_nhdsWithin_of_mem_nhds near, self_mem_nhdsWithin] with u hu hk
    exact lt_of_not_ge fun h => hu ⟨hk.1,h⟩
  obtain ⟨c,hc,min⟩ := lsc.exists_isMinOn ⟨y,yK⟩ comp
  refine ⟨c,hc.1,fun x hx => ?_⟩
  have e : f c ≤ f x := by
    rcases le_total (f x) (f y) with l|l
    · exact min (show x ∈ K from ⟨hx,l⟩)
    exact hc.2.trans l
  unfold f at e
  linarith only [e]

noncomputable def supported : SupportedPhase where
  domain := J
  φ := φ
  atSlope := fun t => (p.minimizer t).choose
  measurable := p.measurable
  convex := p.convex
  mem := fun t => (p.minimizer t).choose_spec.1
  support := fun t => (p.minimizer t).choose_spec.2

theorem supported_closed : p.supported.ClosedCuts := p.closed_tilt

end ClosedPhase

end Matheron.Contact
