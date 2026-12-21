import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.FieldSimp

/-! Lift a nonvanishing path from one by patching principal logarithms
of ratios. The path can cross the negative real axis any number of times. -/
open Set Filter Metric
open scoped Topology unitInterval
noncomputable section
namespace Matheron.Contact

theorem path_log {γ : I → ℂ} (ct : Continuous γ) (nz : ∀ t, γ t ≠ 0) (one : γ 0 = 1) :
    ∃ L : I → ℂ, Continuous L ∧ L 0 = 0 ∧ ∀ t, Complex.exp (L t) = γ t := by
  let U (x : I) := (fun s => γ s / γ x) ⁻¹' Complex.slitPlane
  have cover : univ ⊆ ⋃ x, U x := by
    intro s _
    apply mem_iUnion.mpr
    refine ⟨s,?_⟩
    change γ s / γ s ∈ Complex.slitPlane
    rw [div_self (nz s)]
    exact Complex.one_mem_slitPlane
  obtain ⟨t,t0,mono,⟨N,hN⟩,pieces⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := U)
      (fun x => Complex.isOpen_slitPlane.preimage (ct.div_const (γ x))) cover
  have step (n : ℕ) : ∃ L : I → ℂ, Continuous L ∧ L 0 = 0 ∧
      ∀ s, Complex.exp (L s) = γ (min s (t n)) := by
    induction n with
    | zero =>
      refine ⟨fun _ => 0,continuous_const,rfl,fun s => ?_⟩
      rw [t0,min_eq_right (show (0:I) ≤ s from bot_le),one,Complex.exp_zero]
    | succ n ih =>
      obtain ⟨L,cl,zero,ex⟩ := ih
      obtain ⟨x,hx⟩ := pieces n
      let a := t n
      let b := t (n+1)
      have ab : a ≤ b := mono n.le_succ
      let c (s : I) := min (max s a) b
      have cc : Continuous c := (continuous_id.max continuous_const).min continuous_const
      let g (s : I) := Complex.log (γ (c s) / γ x)
      have cg : Continuous g := ((ct.comp cc).div_const _).clog fun s =>
        hx (show c s ∈ Icc a b from ⟨le_min (le_max_right _ _) ab,min_le_right _ _⟩)
      have c0 : c 0 = a := by
        unfold c
        rw [max_eq_right (show (0:I) ≤ a from bot_le),min_eq_left ab]
      refine ⟨fun s => L s+(g s-g 0),cl.add (cg.sub continuous_const),
        by simp [zero],fun s => ?_⟩
      rw [Complex.exp_add,ex]
      change γ (min s a)*Complex.exp (g s-g 0) = γ (min s b)
      rcases le_total s a with sa | sa
      · have eq : c s = c 0 := by
          rw [c0]
          exact (congrArg (fun u => min u b) (max_eq_right sa)).trans (min_eq_left ab)
        unfold g
        rw [eq,sub_self,Complex.exp_zero,mul_one,min_eq_left sa,min_eq_left (sa.trans ab)]
      · have eq : c s = min s b := by unfold c; rw [max_eq_left sa]
        unfold g
        rw [min_eq_right sa,eq,c0,Complex.exp_sub,Complex.exp_log (div_ne_zero (nz _) (nz _)),
          Complex.exp_log (div_ne_zero (nz _) (nz _))]
        field_simp [nz]
  obtain ⟨L,ctL,z,e⟩ := step N
  refine ⟨L,ctL,z,fun s => ?_⟩
  rw [e,hN _ le_rfl,min_eq_left (show s ≤ (1:I) from le_top)]

end Matheron.Contact
