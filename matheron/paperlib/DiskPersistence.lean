import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Connected.Clopen

/-! A holomorphic factor cannot lose its last zero in a disk without
vanishing on the boundary. Zeros may collide and need no labels. -/
open Set Filter Metric
open scoped Topology unitInterval
noncomputable section
namespace Matheron.Contact

theorem disk_zero {c : ℂ} {r : ℝ} (nr : r ≠ 0) {f : ℂ → ℂ} (df : Differentiable ℂ f)
    {w : ℂ} (hw : w ∈ closedBall c r)
    (small : ∀ z ∈ sphere c r, 2 * ‖f w‖ < ‖f z‖) :
    ∃ z ∈ closedBall c r, f z = 0 := by
  by_contra! no
  have d : DifferentiableOn ℂ (fun z => f w / f z) (closedBall c r) :=
    (differentiable_const _).differentiableOn.div df.differentiableOn no
  have b (z : ℂ) (hz : z ∈ frontier (closedBall c r)) : ‖f w / f z‖ ≤ 1/2 := by
    rw [frontier_closedBall _ nr] at hz
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (no z (sphere_subset_closedBall hz)))]
    linarith only [small z hz]
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall
    (isClosed_closedBall.diffContOnCl_iff.mpr d) b (subset_closure hw)
  rw [div_self (no w hw),norm_one] at h
  norm_num at h

theorem disk_persistence {T : Type} [TopologicalSpace T] [PreconnectedSpace T]
    [CompactSpace T] [T2Space T] {g : T → ℂ → ℂ}
    (ct : Continuous (Function.uncurry g)) (an : ∀ t, Differentiable ℂ (g t))
    (free : ∀ t, ∀ z ∈ sphere (0:ℂ) 1, g t z ≠ 0)
    {a : T} (seed : g a 0 = 0) : ∀ t, ∃ z ∈ closedBall (0:ℂ) 1, g t z = 0 := by
  let S := {t | ∃ z ∈ closedBall (0:ℂ) 1, g t z = 0}
  have closed : IsClosed S := by
    have k := (isCompact_univ (X := T)).prod (isCompact_closedBall (0:ℂ) 1)
    have c := (k.inter_right (isClosed_eq ct (continuous_const (y := (0:ℂ))))).image
      continuous_fst
    have eq : S = Prod.fst '' ((univ ×ˢ closedBall (0:ℂ) 1) ∩
        {p : T × ℂ | Function.uncurry g p = 0}) := by
      ext t
      constructor
      · rintro ⟨z,hz,h⟩
        exact ⟨(t,z),⟨⟨mem_univ t,hz⟩,h⟩,rfl⟩
      · rintro ⟨⟨t,z⟩,⟨⟨_,hz⟩,h⟩,rfl⟩
        exact ⟨z,hz,h⟩
    rw [eq]
    exact c.isClosed
  have op : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨w,hw,eq⟩
    let U := {p : T × ℂ | 2 * ‖g p.1 w‖ < ‖g p.1 p.2‖}
    have o : IsOpen U := isOpen_lt (continuous_const.mul
      (ct.comp (continuous_fst.prodMk continuous_const)).norm) ct.norm
    have sub : ({t} : Set T) ×ˢ sphere (0:ℂ) 1 ⊆ U := by
      rintro ⟨x,z⟩ ⟨(hx : x = t),hz⟩
      subst x
      change 2 * ‖g t w‖ < ‖g t z‖
      rw [eq,norm_zero,mul_zero]
      exact norm_pos_iff.mpr (free t z hz)
    obtain ⟨A,B,ha,_,atA,atB,ab⟩ := generalized_tube_lemma isCompact_singleton
      (isCompact_sphere _ _) o sub
    apply mem_of_superset (ha.mem_nhds (atA (mem_singleton t)))
    intro u hu
    exact disk_zero one_ne_zero (an u) hw (fun z hz => @ab (u,z) ⟨hu,atB hz⟩)
  have full := (show IsClopen S from ⟨closed,op⟩).eq_univ
    ⟨a,0,mem_closedBall_self zero_le_one,seed⟩
  exact fun t => show t ∈ S by rw [full]; exact mem_univ t

end Matheron.Contact
