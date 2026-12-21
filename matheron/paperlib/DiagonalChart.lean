import DiagonalCap
import JohnFrame

/-! The two diagonal projections share a section calculation. Use
(s,x)=(x±y,x), reflecting the two oblique normals for the minus sign. -/
open Set Real Matheron.FourRays
open scoped Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "Pair" => ℝ × ℝ
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : Set E} {μ : E ≃L[ℝ] Pair} {β γ θ : ℝ}

private def shear (δ : ℝ) (hd : δ^2 = 1) : Pair ≃L[ℝ] Pair :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (p.1+δ*p.2,p.1)
      invFun := fun p => (p.2,δ*(p.1-p.2))
      left_inv := by
        intro p
        apply Prod.ext
        · rfl
        · change δ*(p.1+δ*p.2-p.1) = p.2
          linear_combination p.2 * hd
      right_inv := by
        intro p
        apply Prod.ext
        · change p.2+δ*(δ*(p.1-p.2)) = p.1
          linear_combination (p.1-p.2) * hd
        · rfl
      map_add' := by intro x y; ext <;> simp; ring
      map_smul' := by intro b x; ext <;> simp [smul_eq_mul]; ring }

theorem diagonal_chart (f : JohnFrame T μ β γ) (angle : θ = π/4 ∨ θ = -(π/4)) :
    ∃ (e : E ≃L[ℝ] Pair) (c b d v : ℝ),
      (∀ p, (e p).1 = (cos θ*(μ p).1 + sin θ*(μ p).2)/(√2/2)) ∧
      DiagonalStrip (e '' T) c b d v := by
  obtain ⟨δ,hd,cs,ss,sg⟩ : ∃ δ : ℝ, δ^2 = 1 ∧ cos θ = √2/2 ∧ sin θ = √2/2*δ ∧
      (δ = 1 ∨ δ = -1) := by
    rcases angle with rfl|rfl
    · exact ⟨1,by norm_num,cos_pi_div_four,by rw [sin_pi_div_four,mul_one],Or.inl rfl⟩
    · exact ⟨-1,by norm_num,by rw [cos_neg,cos_pi_div_four],
        by rw [sin_neg,sin_pi_div_four,mul_neg_one],Or.inr rfl⟩
  let e := μ.trans (shear δ hd)
  have axis (p : E) : (e p).1 = (cos θ*(μ p).1 + sin θ*(μ p).2)/(√2/2) := by
    change (μ p).1 + δ*(μ p).2 = _
    rw [cs,ss,eq_div_iff (by positivity)]
    ring
  have disk (s x : ℝ) (h : x^2+(s-x)^2 ≤ 1) : (s,x) ∈ e '' T := by
    refine ⟨e.symm (s,x),f.disk _ ?_,e.apply_symm_apply _⟩
    have eq : μ (e.symm (s,x)) = (x,δ*(s-x)) := μ.apply_symm_apply _
    rw [eq]
    change x^2+(δ*(s-x))^2 ≤ 1
    rwa [mul_pow,hd,one_mul]
  have sides (s x : ℝ) (mem : (s,x) ∈ e '' T) :
      |x| ≤ 1 ∧ |cos β*x+sin β*(δ*(s-x))| ≤ 1 ∧ |sin γ*(δ*(s-x))-cos γ*x| ≤ 1 := by
    obtain ⟨p,hp,h⟩ := mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show ((e p).1,(e p).2) = (s,x) from h)
    have eq : δ*((e p).1-(e p).2) = (μ p).2 := by
      change δ*((μ p).1+δ*(μ p).2-(μ p).1) = _
      linear_combination (μ p).2 * hd
    rw [eq]
    exact f.strips p hp
  rcases sg with h|h
  · refine ⟨e,_,_,_,_,axis,f.ordered.normals,disk,fun s x hx => ?_⟩
    have a := sides s x hx
    rw [h,one_mul] at a
    exact ⟨a.1,(abs_le.mp a.2.1).2,(abs_le.mp a.2.2).2⟩
  · refine ⟨e,_,_,_,_,axis,f.ordered.normals.swap,disk,fun s x hx => ?_⟩
    have a := sides s x hx
    rw [h,neg_one_mul] at a
    exact ⟨a.1,by linarith only [(abs_le.mp a.2.2).1],by linarith only [(abs_le.mp a.2.1).1]⟩

end Matheron.Boundary
