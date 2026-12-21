import GenericFibre

/-! Any point of the actual section gives exponential lower bounds
on the real axes, including at a boundary point of the section. -/
open Set MeasureTheory Filter Matheron.Contact Matheron.Liu
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "Frame" => (E ≃L[ℝ] (X × Y))

theorem fibre_body {K : Set E} (e : Frame) (hK : Body K) {x : X}
    (pos : 0 < fibreVolume (e '' K) x) : Body (sec4 (e '' K) x) := by
  let S := sec4 (e '' K) x
  have cv : Convex ℝ S := slice_convex (hK.convex.linear_image e.toLinearEquiv.toLinearMap) x
  have k : IsCompact S := sec4_compact (hK.compact.image e.continuous) x
  have full : (interior S).Nonempty := by
    by_contra empty
    have null := cv.addHaar_frontier volume
    change volume (frontier S) = 0 at null
    rw [frontier,not_nonempty_iff_eq_empty.mp empty,sdiff_empty,k.isClosed.closure_eq] at null
    exact pos.ne' (by change volume.real S = 0; rw [measureReal_def,null,ENNReal.toReal_zero])
  exact ⟨cv,k,full⟩

theorem fibre_lower {K : Set E} (e : Frame) (hK : Body K) {x : X}
    (pos : 0 < fibreVolume (e '' K) x) {z : E} (hz : z ∈ K) (ex : (e z).1 = x)
    {v : E} {s : ℝ} (lt : s < ⟪v,z⟫) :
    ∃ B : ℝ, ∀ t : ℝ, 0 ≤ t → Real.exp (B + s*t) ≤
      ‖fibreIntegral (e '' K) (fibreWeight e (axis (t • v))) x / (fibreVolume (e '' K) x : ℂ)‖ := by
  let S := sec4 (e '' K) x
  have cv : Convex ℝ S := slice_convex (hK.convex.linear_image e.toLinearEquiv.toLinearMap) x
  have k : IsCompact S := sec4_compact (hK.compact.image e.continuous) x
  have full := (fibre_body e hK pos).full
  let a (y : Y) := ⟪v,e.symm (x,y)⟫
  have ca : Continuous a := by unfold a; fun_prop
  let U := interior S ∩ {y | s < a y}
  have vo : IsOpen U := isOpen_interior.inter (isOpen_lt continuous_const ca)
  have vs : U ⊆ S := fun _ h => interior_subset h.1
  have vn : U.Nonempty := by
    by_contra empty
    have sub : interior S ⊆ {y | a y ≤ s} :=
      fun y hy => show a y ≤ s from le_of_not_gt fun h => empty ⟨y,hy,h⟩
    have h := closure_minimal sub (isClosed_le ca continuous_const)
    rw [cv.closure_interior_eq_closure_of_nonempty_interior full,k.isClosed.closure_eq] at h
    have mem : (e z).2 ∈ S := ⟨z,hz,Prod.ext ex rfl⟩
    have le : a (e z).2 ≤ s := h mem
    unfold a at le
    rw [← ex,Prod.mk.eta,e.symm_apply_apply] at le
    exact lt.not_ge le
  have vf : volume U ≠ ⊤ := (measure_mono vs |>.trans_lt k.measure_lt_top).ne
  have pu : 0 < volume.real U := ENNReal.toReal_pos (vo.measure_pos volume vn).ne' vf
  refine ⟨Real.log (volume.real U / volume.real S),fun t ht => ?_⟩
  have eq : fibreIntegral (e '' K) (fibreWeight e (axis (t • v))) x =
      Complex.ofReal (∫ y in S, Real.exp (t*a y)) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with y
    change Complex.exp (⟪t • v,e.symm (x,y)⟫:ℂ) = _
    rw [real_inner_smul_left,Complex.ofReal_exp]
  change 0 < volume.real S at pos
  unfold fibreVolume
  rw [eq,Real.exp_add,Real.exp_log (div_pos pu pos),mul_comm s,div_mul_eq_mul_div,
    norm_div,Complex.norm_real,Complex.norm_real]
  change _ ≤ _ / ‖volume.real S‖
  rw [Real.norm_of_nonneg pos.le]
  refine div_le_div_of_nonneg_right ?_ pos.le
  have hi : IntegrableOn (fun y => Real.exp (t*a y)) S :=
    (show Continuous (fun y => Real.exp (t*a y)) by fun_prop).continuousOn.integrableOn_compact k
  calc
    _ = ∫ _ in U, Real.exp (t*s) := by rw [setIntegral_const,smul_eq_mul]
    _ ≤ ∫ y in U, Real.exp (t*a y) := by
      apply setIntegral_mono_on (integrableOn_const vf) (hi.mono_set vs) vo.measurableSet
      exact fun _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt h.2) ht)
    _ ≤ ∫ y in S, Real.exp (t*a y) := setIntegral_mono_set hi
      (.of_forall fun _ => (Real.exp_pos _).le) (.of_forall vs)
    _ ≤ _ := le_abs_self _

end Matheron.Boundary
