import HexAxis

/-! Three consecutive vertices of the affine hexagon. The phase
at their sum is even. This gives both the exceptional columns and
the free odd levels in the sector between the two side normals. -/
open Set MeasureTheory Matheron.Liu Matheron.FourRays
open scoped Real Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.DoubleTilt.Turn

local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "P" => ℝ × ℝ
variable {S : Set X} {e : X ≃L[ℝ] P} {u v : X}

private theorem unique_vertex (shape : e '' S = hex) (p : P) (hp : p ∈ hex)
    (a b : ℝ) (high : ∀ z ∈ hex, a*z.1+b*z.2 ≤ a*p.1+b*p.2)
    (eq : ∀ z ∈ hex, a*z.1+b*z.2 = a*p.1+b*p.2 → z = p) :
    e.symm p ∈ S.extremePoints ℝ := by
  have inside {x} (hx : x ∈ S) : e x ∈ hex := shape ▸ mem_image_of_mem e hx
  refine ⟨?_,?_⟩
  · rw [← shape] at hp
    obtain ⟨x,hx,rfl⟩ := hp
    simpa using hx
  rintro x hx y hy ⟨c,d,hc,hd,h,mid⟩
  apply e.injective
  rw [e.apply_symm_apply]
  apply eq _ (inside hx)
  apply le_antisymm (high _ (inside hx))
  have ep := congrArg e mid
  rw [map_add,map_smul,map_smul,e.apply_symm_apply] at ep
  have left := congrArg Prod.fst ep
  have right := congrArg Prod.snd ep
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at left right
  apply (mul_le_mul_iff_right₀ hc).mp
  linarith only [mul_le_mul_of_nonneg_left (high _ (inside hy)) hd.le,
    congrArg (fun t => t * (a*p.1+b*p.2)) h,congrArg (fun t => a*t) left,
    congrArg (fun t => b*t) right]

theorem hex_vertices (shape : e '' S = hex) :
    e.symm (1,1) ∈ S.extremePoints ℝ ∧ e.symm (-1,1) ∈ S.extremePoints ℝ ∧
    e.symm (2,0) ∈ S.extremePoints ℝ := by
  have bd (z : P) (hz : z ∈ hex) :
      z.2 ≤ 1 ∧ z.1 + z.2 ≤ 2 ∧ -z.1 + z.2 ≤ 2 ∧ z.1 - z.2 ≤ 2 := by
    obtain ⟨lo,hi⟩ := abs_le.mp (le_refl |z.2|)
    obtain ⟨l,r⟩ := abs_le.mp (le_refl |z.1|)
    have s := hz.1
    have d := hz.2
    exact ⟨hi.trans s,by linarith,by linarith,by linarith⟩
  refine ⟨unique_vertex shape _ (by norm_num [hex]) 1 2 ?_ ?_,
    unique_vertex shape _ (by norm_num [hex]) (-1) 2 ?_ ?_,
    unique_vertex shape _ (by norm_num [hex]) 1 0 ?_ ?_⟩
  all_goals
    intro z hz
    obtain ⟨h,i,j,k⟩ := bd z hz
    first | linarith | (intro q; apply Prod.ext <;> dsimp only at * <;> linarith)

theorem hex_phase {V : Set X} (sub : S.extremePoints ℝ ⊆ V)
    (f : SideFrame S e u v) (shape : e '' S = hex) {a b : ℝ}
    (h : a • u + b • v ∈ vertexPhases V) :
    ∃ i j : ℤ, a = i ∧ b = j ∧ Even (i+j) := by
  obtain ⟨p,q,r⟩ := hex_vertices shape
  obtain ⟨d,hd⟩ := h
  obtain ⟨i,hi⟩ := hd _ (sub p)
  obtain ⟨j,hj⟩ := hd _ (sub q)
  obtain ⟨k,hk⟩ := hd _ (sub r)
  simp only [inner_add_left,real_inner_smul_left,← f.first,← f.second,e.apply_symm_apply] at hi hj hk
  refine ⟨i-j,d+i+j,by push_cast; linarith,by push_cast; linarith,?_⟩
  have ed : d = 2*(i-j-k) := by
    have t : (d:ℝ) = 2*((i:ℝ)-j-k) := by linarith
    exact_mod_cast t
  exact ⟨i+(i-j-k),by omega⟩

theorem SideFrame.hex_grid (f : SideFrame S e u v) (shape : e '' S = hex)
    (sing : SingularPhases S u v) : SingularGrid S u v (1 : ZMod 2) 1 := by
  intro w z hit crit
  obtain ⟨i,j,hi,hj,t,ht⟩ := hex_phase (V := S.extremePoints ℝ) (Subset.refl _) f shape
    (sing w z hit crit)
  refine ⟨i,j,(div_eq_iff Real.pi_ne_zero).mp hi,(div_eq_iff Real.pi_ne_zero).mp hj,?_⟩
  rw [← add_smul,ht,add_smul,← two_nsmul]
  simp only [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

end Matheron.DoubleTilt.Turn
