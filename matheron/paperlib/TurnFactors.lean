import TurnBranches

/-! The local turn criterion for two holomorphic factors. The large
circle controls each count. On the outer parameter circle we only
need lower bounds on two smaller circles for the product itself. -/
open Set Filter Metric Matheron.Contact
open scoped Topology ComplexConjugate
noncomputable section
namespace Matheron.DoubleTilt.Turn

variable {F G : ℂ → ℂ → ℂ} {r : ℝ}

/-- If both factors start with one zero, their branches must meet
at a real point. No reality condition on a separate factor is used. -/
theorem common_zero (hr : 0 < r)
    (cf : Continuous (Function.uncurry F)) (cg : Continuous (Function.uncurry G))
    (df : ∀ v, Differentiable ℂ (F v)) (dg : ∀ v, Differentiable ℂ (G v))
    (free : ∀ v ∈ closedBall (0:ℂ) r, ∀ u ∈ sphere (0:ℂ) (3*r), F v u * G v u ≠ 0)
    (first : count (F r) (3*r) = 1) (second : count (G r) (3*r) = 1)
    (small : ∀ v ∈ sphere (0:ℂ) r, ∀ w ∈ ({v,-v} : Set ℂ), ∀ u ∈ sphere w (r/2),
      2 * ‖F v w * G v w‖ < ‖F v u * G v u‖)
    (real : ∀ t ∈ Icc (-r) r, ∀ u ∈ closedBall (0:ℂ) (3*r),
      F t u * G t u = 0 → F t (conj u) * G t (conj u) = 0) :
    ∃ t ∈ Icc (-r) r, ∃ y ∈ Icc (-(3*r)) (3*r), F t y = 0 ∧ G t y = 0 := by
  obtain ⟨a,ca,ha⟩ := branch hr (by positivity) cf df
    (fun v hv u hu e => free v hv u hu (mul_eq_zero_of_left e _)) first
  obtain ⟨b,cb,hb⟩ := branch hr (by positivity) cg dg
    (fun v hv u hu e => free v hv u hu (mul_eq_zero_of_right _ e)) second
  have roots {v u : ℂ} (hv : v ∈ closedBall 0 r) (hu : u ∈ closedBall 0 (3*r))
      (h : F v u * G v u = 0) : u = a v ∨ u = b v :=
    (mul_eq_zero.mp h).imp ((ha v hv).2.2 _ hu) ((hb v hv).2.2 _ hu)
  have rim (v : ℂ) (hv : v ∈ sphere (0:ℂ) r) : Opposite r v (a v) (b v) := by
    have norm := mem_sphere_zero_iff_norm.mp hv
    have near {w : ℂ} (hw : w ∈ ({v,-v} : Set ℂ)) (size : ‖w‖ = r) :
        ‖a v-w‖ < r ∨ ‖b v-w‖ < r := by
      obtain ⟨u,mem,hit⟩ := disk_zero (half_pos hr).ne' ((df v).mul (dg v))
        (mem_closedBall_self (half_pos hr).le) (small v hv w hw)
      have hu : dist u w ≤ r/2 := mem
      have inside : u ∈ closedBall (0:ℂ) (3*r) := by
        rw [mem_closedBall]
        have := dist_triangle u w 0
        rw [dist_zero_right w,size] at this
        linarith
      have close : ‖u-w‖ < r := by rw [← dist_eq_norm]; exact hu.trans_lt (half_lt_self hr)
      rcases roots (sphere_subset_closedBall hv) inside hit with e|e
      · exact .inl (e ▸ close)
      exact .inr (e ▸ close)
    have apart (u : ℂ) (p : ‖u-v‖ < r) (q : ‖u-(-v)‖ < r) : False := by
      rw [← dist_eq_norm,dist_comm] at p
      rw [← dist_eq_norm] at q
      have t := dist_triangle v u (-v)
      rw [dist_eq_norm v (-v),sub_neg_eq_add,← two_smul ℝ,norm_smul,norm] at t
      norm_num at t
      linarith
    rcases near (w := v) (by simp) norm with p|p <;>
      rcases near (w := -v) (by simp) (by rwa [norm_neg]) with q|q
    · exact (apart _ p q).elim
    · exact .inl ⟨p,q⟩
    · exact .inr ⟨p,q⟩
    exact (apart _ p q).elim
  have sub (t : ℝ) (ht : t ∈ Icc (-r) r) : (t:ℂ) ∈ closedBall 0 r := by
    simpa [mem_closedBall,Real.norm_eq_abs] using abs_le.mpr ht
  have stable (t : ℝ) (ht : t ∈ Icc (-r) r) : Stable (a t) (b t) := by
    have hv := sub t ht
    have step {u : ℂ} (hu : u ∈ closedBall 0 (3*r)) (hit : F t u * G t u = 0) :
        conj u = a t ∨ conj u = b t :=
      roots hv (by simpa [mem_closedBall] using hu) (real t ht u hu hit)
    exact ⟨step (ha t hv).1 (mul_eq_zero_of_left (ha t hv).2.1 _),
      (step (hb t hv).1 (mul_eq_zero_of_right _ (hb t hv).2.1)).symm⟩
  obtain ⟨t,ht,eq,im⟩ := collision hr ca cb rim stable
  obtain ⟨mem,hf,_⟩ := ha t (sub t ht)
  have hg := (hb t (sub t ht)).2.1
  have id : ((a t).re:ℂ) = a t := Complex.ext rfl im.symm
  refine ⟨t,ht,(a t).re,abs_le.mp ((Complex.abs_re_le_norm _).trans ?_),?_,?_⟩
  · simpa [mem_closedBall] using mem
  · rwa [id]
  rwa [id,eq]

end Matheron.DoubleTilt.Turn
