import DilationKernel
import PoleSamples
import ContactGrid

/-! A recurring row makes every row ratio rational in column slope.
The observations at zero and at one generic tilt exclude an
uncountable set of column scales. -/

open Set Matheron.Contact
open scoped Pointwise
noncomputable section
namespace Matheron.DoubleTilt

local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {ι κ : Type} {x : ι → ℝ} {y : κ → ℝ} {a : ι → ℝ} {b : κ → ℝ}
    {P : Set X} {d e : ℕ}

def ScaleMatrix (x : ι → ℝ) (y : κ → ℝ) (P : Set X) (a : ι → ℝ) (b : κ → ℝ)
    (d e : ℕ) :=
  ∀ u : X, ∃ (p : ι → Polynomial ℝ) (q : κ → Polynomial ℝ),
    (∀ i, (p i).natDegree ≤ d) ∧ (∀ j, (q j).natDegree ≤ e) ∧
    ∀ i j, laplace ((a i + b j) • P) u = (p i).eval (y j) * (q j).eval (x i)

theorem ScaleMatrix.polygonal (grid : ScaleMatrix x y P a b d e) (body : Body P)
    (sym : -P = P) (pos : ∀ i j, 0 < a i + b j)
    (left : ¬ (range a).Countable) (right : ¬ (range b).Countable) :
    FourRays.FiniteHull P := by
  apply polygon_of_rank (V := Fin (d+1) × Fin (e+1) → ℝ) body sym left right
  intro u
  obtain ⟨p,q,dp,dq,fac⟩ := grid u
  obtain ⟨v,w,eq⟩ := slope_rank (x := x) (y := y) dp dq
  refine ⟨v,w,fun i j => ?_⟩
  rw [← Complex.ofReal_add,dilation_real,← scale_laplace body u (pos i j).le,fac,eq]

theorem ScaleMatrix.ratio (grid : ScaleMatrix x y P a b d e) (body : Body P)
    (pos : ∀ i j, 0 < a i + b j) {r : ι} (repeatRow : Recurs x a r) (i : ι) (u : X) :
    RationalSamples y (fun j => laplace ((a i + b j) • P) u / laplace ((a r + b j) • P) u) := by
  classical
  obtain ⟨p,q,_,dq,fac⟩ := grid u
  obtain ⟨s,size,inj,hs⟩ := repeatRow.copies (e+1)
  have degree (j) : (q j).degree < s.card := by
    apply Polynomial.degree_le_natDegree.trans_lt
    rw [size]
    exact_mod_cast Nat.lt_succ_of_le (dq j)
  obtain ⟨D,N,clear,nz,_⟩ := polynomial_ratio y x q p
    (fun j k => laplace ((a k + b j) • P) u)
    (fun j k => (fac k j).trans (mul_comm _ _)) r i s inj degree
    (fun j k hk => by rw [show a k = a r from hs k hk])
  refine ⟨N,D,fun j => ?_⟩
  have ne : laplace ((a r + b j) • P) u ≠ 0 := by
    rw [scale_laplace body u (pos r j).le]
    exact mul_ne_zero (pow_ne_zero _ (pos r j).ne') (body.laplace_pos _).ne'
  exact ⟨(div_eq_div_iff ne (nz j ne)).mpr ((clear j).trans (mul_comm _ _)),nz j ne⟩

private theorem scale_identity (body : Body P) (u : X) (t : ℝ) {s : ℝ} (p : 0 < s) :
    dilation P u ↑(t*s) = ↑(t^2 * laplace (s • P) (t • u)) := by
  rw [dilation_real,scale_laplace body _ p.le,smul_smul,mul_comm s t,mul_pow,mul_assoc]

theorem ScaleMatrix.no_repeat (grid : ScaleMatrix x y P a b d e) (body : Body P)
    (pos : ∀ i j, 0 < a i + b j) {r : ι} (repeatRow : Recurs x a r)
    {i : ι} (diff : a i ≠ a r) (right : ¬ (range b).Countable)
    {u : X} (roots : {z | dilation P u z = 0}.Infinite) : False := by
  have an := dilation_entire body u
  have nz : ∃ w, dilation P u w ≠ 0 := by
    refine ⟨((1:ℝ):ℂ),?_⟩
    rw [dilation_real]
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) (body.laplace_pos _).ne')
  obtain ⟨t,nt,sep⟩ := disjoint_shift an nz (sub_ne_zero.mpr diff)
  let s (j : κ) := t*(a r + b j)
  have many : ¬ (range s).Countable := by
    intro small
    apply right
    refine (small.image (fun z => z/t - a r)).mono ?_
    rintro _ ⟨j,rfl⟩
    exact ⟨s j,mem_range_self j,by simp [s,mul_div_cancel_left₀ _ nt]⟩
  have shift (j) : (s j : ℂ) + ↑(t*(a i-a r)) = ↑(t*(a i+b j)) := by
    rw [← Complex.ofReal_add]
    unfold s
    congr 1
    ring
  have ne (j) : dilation P u (s j) ≠ 0 := by
    unfold s
    rw [scale_identity body u t (pos r j),scale_laplace body _ (pos r j).le]
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ nt)
      (mul_ne_zero (pow_ne_zero _ (pos r j).ne') (body.laplace_pos _).ne'))
  refine pole_obstruction an roots (mul_ne_zero nt (sub_ne_zero.mpr diff)) sep many
    (fun j => mul_ne_zero nt (pos r j).ne') (grid.ratio body pos repeatRow i 0)
    (grid.ratio body pos repeatRow i (t • u)) (fun j => ?_) (fun j => ?_) ne
  · rw [shift,scale_laplace body _ (pos i j).le,scale_laplace body _ (pos r j).le,
      smul_zero,smul_zero,mul_div_mul_right _ _ (body.laplace_pos 0).ne']
    unfold s
    rw [← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_div,
      mul_pow,mul_pow,mul_div_mul_left _ _ (pow_ne_zero _ nt)]
  · rw [shift,scale_identity body u t (pos i j)]
    unfold s
    rw [scale_identity body u t (pos r j),← Complex.ofReal_div,
      mul_div_mul_left _ _ (pow_ne_zero _ nt)]

end Matheron.DoubleTilt
