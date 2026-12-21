import MixedSupport
import ExpSlopes

/-! Clear a ratio of exponential polynomials, regroup by the real
exponent, then separate slopes on the complex line. -/
open Set Polynomial
noncomputable section
namespace Matheron.Boundary.Mixed
variable {Γ : AddSubgroup ℝ} {S T W : Finset ℝ} {U V P Q : Coeff}

def series (T : Finset ℝ) (U : Coeff) (z : ℂ) :=
  ∑ x ∈ T, Complex.exp (x*z) * ((U x).map Complex.ofRealHom).eval z

private def coeffs (S : Finset ℝ) (U P : Coeff) (x : ℝ) :=
  ∑ y ∈ S, U (x-y) * P y

private theorem multiply (outside : ∀ x ∉ T, U x = 0)
    (cover : ∀ x ∈ T, ∀ y ∈ S, x+y ∈ W) (P : Coeff) (z : ℂ) :
    series T U z * series S P z = series W (coeffs S U P) z := by
  classical
  unfold series coeffs
  simp only [Polynomial.map_sum,eval_finsetSum,Finset.mul_sum]
  rw [Finset.sum_comm (s := W)]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.sum_mul]
  have sub : T.image (· + y) ⊆ W := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hw
    exact cover x hx y hy
  refine Eq.trans ?_ (Finset.sum_subset sub ?_)
  · rw [Finset.sum_image (fun _ _ _ _ e => add_right_cancel e)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [add_sub_cancel_right,Polynomial.map_mul,eval_mul,Complex.ofReal_add,add_mul,Complex.exp_add]
    ring
  intro w _ hw
  have ne : w-y ∉ T := fun h => hw (Finset.mem_image.mpr ⟨_,h,sub_add_cancel _ _⟩)
  simp [outside _ ne]

private theorem unique (eq : ∀ z, series W U z = series W V z) (x : ℝ) (hx : x ∈ W) :
    U x = V x := by
  classical
  let F (z : ℂ) := (U z.re - V z.re).map Complex.ofRealHom
  have rel : Edge.ExpRelation (W.image Complex.ofReal) F := by
    intro z
    rw [Finset.sum_image Complex.ofReal_injective.injOn]
    simpa only [F,Complex.ofReal_re,Polynomial.map_sub,eval_sub,mul_sub,Finset.sum_sub_distrib,
      series,sub_eq_zero] using eq z
  have van := Edge.separate_slopes rel x (Finset.mem_image_of_mem Complex.ofReal hx)
  change Polynomial.map Complex.ofRealHom (U x - V x) = 0 at van
  exact sub_eq_zero.mp (Polynomial.map_injective Complex.ofRealHom
    Complex.ofReal_injective (van.trans (Polynomial.map_zero _).symm))

/-- The two polynomials in the ratio are normalized independently at
their leading exponent. The shift of the second row has already been made. -/
def Ratio (Γ : AddSubgroup ℝ) (U V : Coeff) : Prop :=
  ∃ (T S : Finset ℝ) (P Q : Coeff), (∀ x ∉ T, U x = 0 ∧ V x = 0) ∧
    0 ∈ S ∧ P 0 ≠ 0 ∧ Q 0 ≠ 0 ∧ (∀ y ∈ S, y ∈ Γ ∧ y ≤ 0) ∧
    ∀ z, series T U z * series S P z = series T V z * series S Q z

theorem Ratio.coefficients (r : Ratio Γ U V) :
    Relation Γ U V ∧ {x | U x ≠ 0 ∨ V x ≠ 0}.Finite := by
  classical
  obtain ⟨T,S,P,Q,out,m,np,nq,neg,eq⟩ := r
  refine ⟨⟨S,P,Q,m,np,nq,neg,?_⟩,T.finite_toSet.subset ?_⟩
  · intro x
    let W := insert x ((T ×ˢ S).image fun t => t.1+t.2)
    have cover : ∀ a ∈ T, ∀ b ∈ S, a+b ∈ W := fun a ha b hb =>
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩)
    apply unique (W := W) (U := coeffs S U P) (V := coeffs S V Q) _ x (Finset.mem_insert_self _ _)
    intro z
    rw [← multiply (fun a h => (out a h).1) cover,← multiply (fun a h => (out a h).2) cover,eq]
  intro x hx
  by_contra ne
  exact hx.elim (fun h => h (out x ne).1) (fun h => h (out x ne).2)

end Matheron.Boundary.Mixed
