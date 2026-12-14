import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Slice

/-- At each frequency the four reflected transforms form a positive
matrix of rank one. The bottom and right entries are ratios to the
top-left entry. -/
def block (a b c d u v w z p q r s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![a, a*p, b, b*q;
     a*u, a*u*p, b*v, b*v*q;
     c, c*r, d, d*s;
     c*w, c*w*r, d*z, d*z*s]

theorem block_det (a b c d u v w z p q r s : ℝ) :
    (block a b c d u v w z p q r s).det =
      -(a*b*c*d) * (v-u) * (z-w) * (r-p) * (s-q) := by
  rw [Matrix.det_succ_row_zero]
  rw [Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  norm_num [block, Fin.succAbove, Fin.succ]
  ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An analytic function which is nonzero somewhere is nonzero
simultaneously with any given continuous function nonzero somewhere. -/
private theorem meet {f g : E → ℝ} (hf : AnalyticOnNhd ℝ f univ) (hg : Continuous g)
    {a b : E} (ha : f a ≠ 0) (hb : g b ≠ 0) : ∃ t, f t ≠ 0 ∧ g t ≠ 0 := by
  by_contra! h
  have vanish : f =ᶠ[𝓝 b] (fun _ => 0) := by
    filter_upwards [hg.continuousAt.eventually_ne hb] with x hx
    by_contra hn
    exact hx (h x hn)
  exact ha (congrFun (hf.eq_of_eventuallyEq analyticOnNhd_const vanish) a)

local notation "Args" => E × E × E × E × E

/-- Independent horizontal frequencies x, x', y, y' and one common vertical
frequency t. This condition only concerns the four unnormalised transforms. -/
def fourBlocks (a u p : E → E → E → ℝ) (x x' y y' t : E) :=
  block (a x y t) (a x y' t) (a x' y t) (a x' y' t)
    (u x y t) (u x y' t) (u x' y t) (u x' y' t)
    (p x y t) (p x y' t) (p x' y t) (p x' y' t)

/-- If no four-by-four minor of this form detects the coupling, one
ratio is independent of the opposite horizontal frequency, globally.
No finite-dimensional factorization of the kernel is assumed. -/
theorem rank_alternative (a u p : E → E → E → ℝ)
    (pos : ∀ x y t, 0 < a x y t)
    (hu : AnalyticOnNhd ℝ (fun z : E × E × E => u z.1 z.2.1 z.2.2) univ)
    (hp : AnalyticOnNhd ℝ (fun z : E × E × E => p z.1 z.2.1 z.2.2) univ)
    (h : ∀ x x' y y' t, (fourBlocks a u p x x' y y' t).det = 0) :
    (∀ x y y' t, u x y t = u x y' t) ∨ ∀ x x' y t, p x y t = p x' y t := by
  by_contra! hn
  obtain ⟨⟨x,y,z,t,hx⟩,⟨r,s,w,l,hr⟩⟩ := hn
  let f : Args → ℝ := fun a => u a.1 a.2.2.2.1 a.2.2.2.2 - u a.1 a.2.2.1 a.2.2.2.2
  let g : Args → ℝ := fun a => u a.2.1 a.2.2.2.1 a.2.2.2.2 - u a.2.1 a.2.2.1 a.2.2.2.2
  let j : Args → ℝ := fun a => p a.2.1 a.2.2.1 a.2.2.2.2 - p a.1 a.2.2.1 a.2.2.2.2
  let k : Args → ℝ := fun a => p a.2.1 a.2.2.2.1 a.2.2.2.2 - p a.1 a.2.2.2.1 a.2.2.2.2
  have lift (F : E → E → E → ℝ)
      (H : AnalyticOnNhd ℝ (fun z : E × E × E => F z.1 z.2.1 z.2.2) univ)
      (A B : Args →L[ℝ] E) :
      AnalyticOnNhd ℝ (fun a : Args => F (A a) (B a) a.2.2.2.2) univ := by
    intro a _
    let T : Args →L[ℝ] E := (ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
        (ContinuousLinearMap.snd ℝ _ _)))
    exact (H.comp ((A.prod (B.prod T)).analyticOnNhd (s := univ)) (mapsTo_univ _ _)) a (mem_univ _)
  let x₀ : Args →L[ℝ] E := ContinuousLinearMap.fst ℝ _ _
  let x₁ : Args →L[ℝ] E := (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let yz : Args →L[ℝ] E × E × E :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let y₀ := (ContinuousLinearMap.fst ℝ E (E × E)).comp yz
  let y₁ := (ContinuousLinearMap.fst ℝ E E).comp ((ContinuousLinearMap.snd ℝ _ _).comp yz)
  have af : AnalyticOnNhd ℝ f univ := (lift u hu x₀ y₁).sub (lift u hu x₀ y₀)
  have ag : AnalyticOnNhd ℝ g univ := (lift u hu x₁ y₁).sub (lift u hu x₁ y₀)
  have aj : AnalyticOnNhd ℝ j univ := (lift p hp x₁ y₀).sub (lift p hp x₀ y₀)
  have ak : AnalyticOnNhd ℝ k univ := (lift p hp x₁ y₁).sub (lift p hp x₀ y₁)
  have cg := continuousOn_univ.mp ag.continuousOn
  have ck := continuousOn_univ.mp ak.continuousOn
  obtain ⟨m,hm,hm'⟩ := meet af cg (show f (x,x,z,y,t) ≠ 0 from sub_ne_zero.mpr hx)
    (show g (x,x,z,y,t) ≠ 0 from sub_ne_zero.mpr hx)
  obtain ⟨n,hj,hk⟩ := meet aj ck (show j (s,r,w,w,l) ≠ 0 from sub_ne_zero.mpr hr)
    (show k (s,r,w,w,l) ≠ 0 from sub_ne_zero.mpr hr)
  obtain ⟨⟨a₁,a₂,b₁,b₂,c⟩,h₁,h₂⟩ := meet (af.mul ag)
    (continuousOn_univ.mp (aj.mul ak).continuousOn)
    (show (fun i => f i*g i) m ≠ 0 from mul_ne_zero hm hm')
    (show (fun i => j i*k i) n ≠ 0 from mul_ne_zero hj hk)
  have e := h a₁ a₂ b₁ b₂ c
  rw [fourBlocks, block_det] at e
  have H := mul_ne_zero (mul_ne_zero (mul_ne_zero (pos a₁ b₁ c).ne' (pos a₁ b₂ c).ne')
    (pos a₂ b₁ c).ne') (pos a₂ b₂ c).ne'
  apply mul_ne_zero (neg_ne_zero.mpr H) (mul_ne_zero h₁ h₂)
  simpa only [f,g,j,k, mul_assoc] using e

end Matheron.Slice
