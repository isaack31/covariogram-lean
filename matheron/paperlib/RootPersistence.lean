import DiskPersistence
import QuotientCircle

/-! A nonreal zero of a nonzero entire function persists under a
continuous change of parameters. Multiplicities need not be constant. -/
open Set Filter Metric Matheron.Liu
open scoped Topology
noncomputable section
namespace Matheron.DoubleTilt

theorem real_zeros_of_frequent {T : Type} [TopologicalSpace T] {F : T → ℂ → ℂ}
    (ct : Continuous (Function.uncurry F)) (an : ∀ t, Differentiable ℂ (F t))
    {t : T} (origin : F t 0 ≠ 0)
    (many : ∃ᶠ u in 𝓝 t, ∀ z, F u z = 0 → (z.re:ℂ) = z) :
    ∀ z, F t z = 0 → (z.re:ℂ) = z := by
  intro z hz
  by_contra bad
  have hol := Complex.analyticOnNhd_univ_iff_differentiable.mpr (an t)
  rcases hol.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with zero|away
  · exact origin (zero (mem_univ 0))
  have free : {w | F t w = 0}ᶜ ∈ codiscrete ℂ := away
  obtain ⟨U,op,eq⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp
    (compl_mem_codiscrete_iff.mp free).2 z hz
  have inside : z ∈ U := (show z ∈ U ∩ {w | F t w = 0} by rw [eq]; exact mem_singleton _).1
  have open_ne : IsOpen {w : ℂ | (w.re:ℂ) ≠ w} :=
    isOpen_ne_fun (Complex.continuous_ofReal.comp Complex.continuous_re) continuous_id
  obtain ⟨r,pr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((op.inter open_ne).mem_nhds ⟨inside,bad⟩)
  have no (w : ℂ) (hw : w ∈ sphere z r) : F t w ≠ 0 := by
    intro hit
    have mem : w ∈ U ∩ {w | F t w = 0} := ⟨(sub (sphere_subset_closedBall hw)).1,hit⟩
    rw [eq,mem_singleton_iff] at mem
    rw [mem,mem_sphere,dist_self] at hw
    exact pr.ne hw
  have near : ∀ᶠ u in 𝓝 t, ∀ w ∈ sphere z r, 2 * ‖F u z‖ < ‖F u w‖ := by
    apply tube_eventually (isCompact_sphere _ _)
      (p := fun p => 2 * ‖F p.1 z‖ < ‖F p.1 p.2‖)
    intro w hw
    have c := ct.comp (continuous_fst.prodMk continuous_const :
        Continuous (fun p : T × ℂ => (p.1,z)))
    exact (isOpen_lt (continuous_const.mul c.norm) ct.norm).mem_nhds
      (by simpa [Function.comp_def,Function.uncurry,hz] using norm_pos_iff.mpr (no w hw))
  obtain ⟨u,real,small⟩ := (many.and_eventually near).exists
  obtain ⟨w,hw,root⟩ := Contact.disk_zero pr.ne' (an u) (mem_closedBall_self pr.le) small
  exact (sub hw).2 (real w root)

end Matheron.DoubleTilt
