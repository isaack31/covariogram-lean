import RealReversal

/-! The two reversed polynomials come from the original factors.
The column at infinity is determined by the tilt of the second factor
and the value of the joint mean at the origin of the first axis. -/
open Set Filter Polynomial
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Liu
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
variable {K : Set E} {i j : V} {f g Z : V → ℂ} {p q : E} {n l : ℕ} {Q : ℂ → ℂ[X]}
  {d e : ℝ → ℝ} {H : ℝ → ℝ → ℝ} {a : ℝ → ℝ}

private def rowWeight (i : V) (b : E) (t : ℝ) :=
  Real.exp (((t:ℂ) • i) b).re

private theorem exp_real (ri : ∃ x, i = axis x) (b : E) (t : ℝ) :
    Complex.exp (((t:ℂ) • i) b) = ↑(rowWeight i b t) := by
  obtain ⟨x,rfl⟩ := ri
  unfold rowWeight
  rw [axis_scale,Complex.ofReal_exp]
  rfl

private theorem factor_real (sb : ShiftBound f) (p : E) {v : V} (real : ∃ x, v = axis x) :
    recentered f p v = ↑(recentered f p v).re := by
  obtain ⟨x,rfl⟩ := real
  obtain ⟨A,ax,_⟩ := sb
  have eq : recentered f p (axis x) = ↑(Real.exp (A x - ⟪x,p⟫)) := by
    rw [recentered,ax,Complex.ofReal_exp,Complex.ofReal_exp,← Complex.exp_add,
      Complex.ofReal_sub,sub_eq_add_neg]
    rfl
  rw [eq,Complex.ofReal_re]

private def scaled (f : V → ℂ) (i : V) (n : ℕ) (j : V) (l : ℕ) (b : E)
    (d : ℝ → ℝ) (s : ℝ) :=
  C (s^l * rowWeight j b s / d s) * realJet f i n ((s:ℂ) • j)

/-- The scalars d and e absorb the two base transforms and the
constant Jacobian. The second parameter may have either sign. -/
private theorem joint_eval (prodK : ∀ v, exponentialTransform K v = f v * g v)
    (ri : ∃ x, i = axis x) (rj : ∃ y, j = axis y) (sf : ShiftBound f) (sg : ShiftBound g)
    (af : Along (recentered f p) i n) (ag : Along (recentered g q) j l)
    (pd : ∀ s, 0 < d s) (pe : ∀ t, 0 < e t)
    (joint : ∀ s t : ℝ, exponentialTransform K ((s:ℂ) • j + (t:ℂ) • i) =
      ↑(d s * e t * H s t)) {s t : ℝ} (ps : 0 < s) (ht : t ≠ 0) :
    H s t = (scaled (recentered f p) i n j l (q+p) d s).eval t⁻¹ *
      (scaled (recentered g q) j l i n (q+p) e t).eval s⁻¹ := by
  let v := (s:ℂ) • j + (t:ℂ) • i
  have real : ∃ x, v = axis x := by
    obtain ⟨x,rfl⟩ := ri
    obtain ⟨y,rfl⟩ := rj
    exact ⟨s • y + t • x,by simp only [v,axis_scale,map_add]⟩
  have id : d s * e t * H s t = (recentered f p v).re * (recentered g q v).re *
      (rowWeight j (q+p) s * rowWeight i (q+p) t) := by
    apply Complex.ofReal_injective
    rw [← joint,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul,
      ← factor_real sf p real,← factor_real sg q real,← exp_real rj,← exp_real ri,← Complex.exp_add]
    change exponentialTransform K v = _ * Complex.exp (v (q+p))
    rw [prodK,recentered,recentered,map_add,Complex.exp_add,Complex.exp_neg,Complex.exp_neg]
    have a := Complex.exp_ne_zero (v p)
    have b := Complex.exp_ne_zero (v q)
    field_simp
  have gval := ag.real_eval ((t:ℂ) • i) ps.ne'
  rw [add_comm] at gval
  unfold v at id
  rw [← af.real_eval ((s:ℂ) • j) ht,← gval] at id
  simp only [scaled,eval_mul,eval_C]
  apply mul_left_cancel₀ (mul_pos (pd s) (pe t)).ne'
  rw [id]
  have dp := pd s
  have ep := pe t
  field_simp

private theorem column (hK : Body K) (ri : ∃ x, i = axis x) (rj : ∃ y, j = axis y)
    (sg : ShiftBound g) (ag : Along (recentered g q) j l)
    (other : TiltRow K g f q p j i l n 0 Z Q)
    (joint : ∀ s t : ℝ, exponentialTransform K ((s:ℂ) • j + (t:ℂ) • i) =
      ↑(d s * e t * H s t))
    (lim : Tendsto (H 0) atTop (𝓝 (a 0))) {s : ℝ} (ps : 0 < s) :
    Tendsto (fun t => (scaled (recentered g q) j l i n (q+p) e t).eval s⁻¹)
      atTop (𝓝 ((C (d 0 * a 0) * realReverse (Q 0).coeff l).eval s⁻¹)) := by
  have h := (Complex.continuous_re.tendsto _).comp (other.limit (s:ℂ) 0)
  have conv := (h.mul (lim.const_mul (d 0))).div_const (s^l)
  rw [(other.eval_real hK sg rj ri ps).2,Complex.ofReal_re,
    mul_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ ps.ne'),mul_comm,← eval_C_mul] at conv
  refine conv.congr' ?_
  filter_upwards with t
  have id := joint 0 t
  have zs : (0:ℂ) • j = 0 := by ext1 z; exact zero_mul _
  have zm : (0:ℂ) • (0:V) = 0 := by ext1 z; exact zero_mul _
  rw [Complex.ofReal_zero,zs,zero_add] at id
  have hp : d 0 * e t * H 0 t ≠ 0 := by
    obtain ⟨x,rfl⟩ := ri
    rw [axis_scale,real_normalizer] at id
    exact (Complex.ofReal_injective id) ▸ (hK.laplace_pos _).ne'
  simp only [Function.comp_apply,zm,add_zero,id,exp_real ri,
    ← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_div,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,scaled,eval_C_mul]
  have gval := ag.real_eval ((t:ℂ) • i) ps.ne'
  rw [add_comm] at gval
  rw [← gval]
  obtain ⟨hd,hh⟩ := mul_ne_zero_iff.mp hp
  obtain ⟨hd,he⟩ := mul_ne_zero_iff.mp hd
  field_simp

/-- No polynomial normalization of H is assumed. The first limit in
the joint transform fixes the column, including its constant factor. -/
theorem reversed_rows (hK : Body K) (prodK : ∀ v, exponentialTransform K v = f v * g v)
    (ri : ∃ x, i = axis x) (rj : ∃ y, j = axis y) (sf : ShiftBound f) (sg : ShiftBound g)
    (af : Along (recentered f p) i n) (ag : Along (recentered g q) j l)
    (other : TiltRow K g f q p j i l n 0 Z Q) (nz : (Q 0).coeff l ≠ 0)
    (pd : ∀ s, 0 < d s) (pe : ∀ t, 0 < e t)
    (joint : ∀ s t : ℝ, exponentialTransform K ((s:ℂ) • j + (t:ℂ) • i) =
      ↑(d s * e t * H s t))
    (lim : ∀ s, Tendsto (H s) atTop (𝓝 (a s))) (pa : ∀ s, 0 < a s) :
    ∃ (R S : ℝ → ℝ[X]) (P : ℝ[X]), (∀ t, (S t).natDegree ≤ l) ∧ P.natDegree ≤ l ∧
      (∀ x : ℝ, 0 < x → 0 < (R x).eval 0) ∧ 0 < P.eval 0 ∧
      (∀ x : ℝ, 0 < x → ∀ t : ℝ, t ≠ 0 → H x⁻¹ t = (R x).eval t⁻¹ * (S t).eval x) ∧
      ∀ x : ℝ, 0 < x → a x⁻¹ = (R x).eval 0 * P.eval x := by
  let R (x : ℝ) := scaled (recentered f p) i n j l (q+p) d x⁻¹
  let S := scaled (recentered g q) j l i n (q+p) e
  let P := C (d 0 * a 0) * realReverse (Q 0).coeff l
  have row (x : ℝ) (px : 0 < x) (t : ℝ) (ht : t ≠ 0) :
      H x⁻¹ t = (R x).eval t⁻¹ * (S t).eval x := by
    simpa only [R,S,inv_inv] using joint_eval prodK ri rj sf sg af ag pd pe joint (inv_pos.mpr px) ht
  have col (x : ℝ) (px : 0 < x) : a x⁻¹ = (R x).eval 0 * P.eval x := by
    have right := column hK ri rj sg ag other joint (lim 0) (inv_pos.mpr px)
    rw [inv_inv] at right
    have left := ((R x).continuous.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
    refine tendsto_nhds_unique (lim x⁻¹) ((left.mul right).congr' ?_)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact (row x px t ht.ne').symm
  have pc := mul_pos (pd 0) (pa 0)
  refine ⟨R,S,P,fun _ => (natDegree_C_mul_le _ _).trans (realReverse_degree _ _),
    (natDegree_C_mul_le _ _).trans (realReverse_degree _ _),?_,?_,row,col⟩
  · intro x px
    have h := pa x⁻¹
    rw [col x px] at h
    have e := (other.eval_real hK sg rj ri (inv_pos.mpr px)).1
    rw [inv_inv] at e
    unfold P at h
    rw [eval_C_mul] at h
    exact pos_of_mul_pos_left h (mul_nonneg pc.le e)
  unfold P
  rw [eval_C_mul]
  exact mul_pos pc (other.real_top hK sg rj ri nz)

end Matheron.Liu
