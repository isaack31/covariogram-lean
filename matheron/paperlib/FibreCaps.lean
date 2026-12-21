import CopyShell

/-! A point fibre at an exposed point is uniformly small on a cap.
No regularity of either planar boundary is used. -/
open Set MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {I : Set (X × Y)} {T : Set Y} {u : X} {p : Y}

theorem uniform_copy (k : IsCompact I) (full : (interior T).Nonempty) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ x ∈ Prod.fst '' I, ∃ w : Y,
      {w} + η • sliceAt I x ⊆ T := by
  obtain ⟨z,hz⟩ := full
  obtain ⟨r,pr,sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  obtain ⟨C,c⟩ := k.exists_bound_of_continuousOn (continuous_snd.continuousOn)
  let η := min 1 (r/(|C|+1))
  have pos : 0 < η := by unfold η; positivity
  have sm : η ≤ r/(|C|+1) := min_le_right _ _
  refine ⟨η,pos,min_le_left _ _,fun x _ => ⟨z,?_⟩⟩
  rintro _ ⟨_,e,_,⟨b,hb,rfl⟩,rfl⟩
  apply sub
  rw [mem_singleton_iff.mp e,mem_ball,dist_eq_norm,add_sub_cancel_left,
    norm_smul,Real.norm_of_nonneg pos.le]
  have bd : ‖b‖ ≤ C := c (x,b) hb
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left
    (by linarith only [bd,le_abs_self C] : ‖b‖ < |C|+1) pos)
    ((le_div_iff₀ (by positivity : 0 < |C|+1)).mp sm)

theorem large_copy_on_cap (k : IsCompact I) (base : Body (Prod.fst '' I))
    (point : ∀ x ∈ Prod.fst '' I, ⟪u,x⟫ = base.support 0 u → sliceAt I x ⊆ {p})
    (full : (interior T).Nonempty) {η : ℝ} (pos : 0 < η) :
    ∃ d < base.support 0 u, ∀ x ∈ Prod.fst '' I, d < ⟪u,x⟫ →
      ∃ w : Y, {w} + η • sliceAt I x ⊆ T := by
  obtain ⟨z,hz⟩ := full
  obtain ⟨r,pr,sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  let U := I ∩ {v : X × Y | r ≤ η * ‖v.2-p‖}
  have away : ∃ d < base.support 0 u, ∀ v ∈ U, ⟪u,v.1⟫ ≤ d := by
    rcases U.eq_empty_or_nonempty with h|h
    · exact ⟨_,sub_lt_self _ zero_lt_one,by simp [h]⟩
    have ku : IsCompact U := k.inter_right (isClosed_le continuous_const (by fun_prop))
    obtain ⟨⟨x,b⟩,hx,top⟩ := ku.exists_isMaxOn h
      ((innerSL ℝ u).continuous.comp continuous_fst).continuousOn
    have mem : x ∈ Prod.fst '' I := ⟨(x,b),hx.1,rfl⟩
    have le : ⟪u,x⟫ ≤ base.support 0 u := by simpa [Body.support] using base.le_support 0 u mem
    refine ⟨⟪u,x⟫,le.lt_of_ne (fun eq => ?_),fun _ h => top h⟩
    have e : b = p := point x mem eq hx.1
    have bd : r ≤ η * ‖b-p‖ := hx.2
    exact pr.not_ge (by simpa [e] using bd)
  obtain ⟨d,hd,bd⟩ := away
  refine ⟨d,hd,fun x _ h => ⟨z-η • p,?_⟩⟩
  rintro _ ⟨_,e,_,⟨b,hb,rfl⟩,rfl⟩
  apply sub
  rw [mem_singleton_iff.mp e,mem_ball,dist_eq_norm,
    show z-η • p+η • b-z = η • (b-p) by rw [smul_sub]; abel,
    norm_smul,Real.norm_of_nonneg pos.le]
  exact lt_of_not_ge (fun ge => h.not_ge (bd (x,b) ⟨hb,ge⟩))

end Matheron.Boundary
