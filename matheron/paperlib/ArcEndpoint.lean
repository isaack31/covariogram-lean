import ComponentRows
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.Normed.Module.Convex
import JumpComparison
import TiltedJumps

/-! Any proper common nonzero component with equal moduli has a common
zero at its boundary. All sufficiently small inward displacements on
a geometric orbit remain in that component. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact
open Jumps

def liveArc (A B : ℝ → ℂ) (c : ℝ) : Set ℝ :=
  connectedComponentIn {t | A t ≠ 0 ∧ B t ≠ 0} c

variable {A B : ℝ → ℂ} {a c : ℝ}

theorem nonzeroArc_endpoint (ca : Continuous A) (cb : Continuous B)
    (hA : A c ≠ 0) (hB : B c ≠ 0)
    (eq : ∀ t ∈ liveArc A B c, ‖A t‖ = ‖B t‖)
    (proper : liveArc A B c ≠ univ) (ha : 0 < a) (hlt : a < 1) :
    ∃ t, A t = 0 ∧ B t = 0 ∧ ∀ ε > (0 : ℝ), ∃ d ≠ (0 : ℝ), |d| < ε ∧
      ∀ n : ℕ, t + a^n * d ∈ liveArc A B c := by
  let C := liveArc A B c
  let U := {x | A x ≠ 0 ∧ B x ≠ 0}
  have op : IsOpen C := ((isOpen_ne_fun ca continuous_const).inter
    (isOpen_ne_fun cb continuous_const)).connectedComponentIn
  have z : c ∈ C := mem_connectedComponentIn ⟨hA,hB⟩
  have pc : IsPreconnected C := isPreconnected_connectedComponentIn
  have sub : C ⊆ U := connectedComponentIn_subset U c
  obtain ⟨t,ht⟩ : (frontier C).Nonempty := nonempty_frontier_iff.mpr ⟨⟨c,z⟩,proper⟩
  have out : t ∉ C := by simpa only [op.interior_eq] using ht.2
  have mid : IsPreconnected (closure C ∩ U) :=
    pc.subset_closure (subset_inter subset_closure sub) inter_subset_left
  have dead : t ∉ U := fun h => out (mid.subset_connectedComponentIn
    (show c ∈ closure C ∩ U from ⟨subset_closure z,sub z⟩) inter_subset_right ⟨ht.1,h⟩)
  have e : ‖A t‖ = ‖B t‖ := closure_minimal (s := C) (t := {x | ‖A x‖ = ‖B x‖})
    (fun x hx => eq x hx) (isClosed_eq ca.norm cb.norm) ht.1
  have az : A t = 0 := by
    by_contra hn
    exact dead ⟨hn,norm_ne_zero_iff.mp (e ▸ (norm_ne_zero_iff.mpr hn))⟩
  refine ⟨t,az,norm_eq_zero.mp (e.symm.trans (by rw [az,norm_zero])),?_⟩
  intro ε hε
  obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp ht.1 ε hε
  rw [dist_comm, Real.dist_eq] at hd
  refine ⟨y-t, sub_ne_zero.mpr (fun ey => out (ey ▸ hy)), hd, ?_⟩
  intro n
  have iy : y ∈ interior C := by rwa [op.interior_eq]
  rw [show t + a^n * (y-t) = (1-a^n) • t + a^n • y by simp only [smul_eq_mul]; ring]
  exact interior_subset (pc.convex.combo_closure_interior_mem_interior ht.1 iy
    (sub_nonneg.mpr (pow_le_one₀ ha.le hlt.le)) (pow_pos ha n) (sub_add_cancel _ _))

/-- Local representation at a common zero. Neither a moment bound nor a
modulus gap occurs among the assumptions. -/
def JumpExpansion (A B : ℝ → ℂ) (a t : ℝ) : Prop :=
  ∃ (ι : Type) (s : Drops ι), ∀ᶠ d in 𝓝 (0:ℝ),
    ‖A (t+d)‖ = ‖wave (s.weight d) s.u d‖ ∧
    ‖B (t+d)‖ = ‖wave (s.weight d) s.u (a*d)‖

theorem equal_arc_univ (ca : Continuous A) (cb : Continuous B)
    (hA : A c ≠ 0) (hB : B c ≠ 0) (ha : 0 < a) (hlt : a < 1)
    (expansion : ∀ t, A t = 0 → B t = 0 → JumpExpansion A B a t)
    (eq : ∀ t ∈ liveArc A B c, ‖A t‖ = ‖B t‖) :
    liveArc A B c = univ := by
  by_contra h
  obtain ⟨t,ht,hb,inside⟩ := nonzeroArc_endpoint ca cb hA hB eq h ha hlt
  obtain ⟨ι,s,he⟩ := expansion t ht hb
  obtain ⟨ε,hε,near⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨d,hd,hs,H⟩ := inside (min ε (1/2 / s.D)) (lt_min hε (div_pos (by norm_num) s.pos))
  rw [lt_min_iff] at hs
  have bound := ((lt_div_iff₀ s.pos).mp hs.2).le
  have ex (n : ℕ) := near (y := a^n*d) (by
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (pow_pos ha n)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ha.le hlt.le)) hs.1)
  apply (s.orbit ha hlt hd bound).obstruction
  · intro n
    have hn : A (t+a^n*d) ≠ 0 ∧ B (t+a^n*d) ≠ 0 :=
      connectedComponentIn_subset _ _ (H n)
    exact (norm_pos_iff.mpr hn.1).trans_eq (ex n).1
  · exact fun n => (ex n).1.symm.trans ((eq _ (H n)).trans (ex n).2)

end Matheron.Contact
