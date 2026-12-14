import FibreSums

open Set Module
open scoped Pointwise
noncomputable section
namespace Matheron.Fibre

local notation "Plane" => ℝ × ℝ

def triangle : Set Plane := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ 1}

theorem triangle_body : AsymmetricBody triangle := by
  constructor
  · intro p hp q hq a b ha hb e
    obtain ⟨px,py,ps⟩ := hp
    obtain ⟨qx,qy,qs⟩ := hq
    change 0 ≤ a*p.1+b*q.1 ∧ 0 ≤ a*p.2+b*q.2 ∧ a*p.1+b*q.1+(a*p.2+b*q.2) ≤ 1
    refine ⟨by positivity,by positivity,?_⟩
    linarith [mul_le_mul_of_nonneg_left ps ha,mul_le_mul_of_nonneg_left qs hb]
  · apply (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)).of_isClosed_subset
    · exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
    · rintro ⟨x,y⟩ ⟨hx,hy,h⟩
      change 0 ≤ x at hx
      change 0 ≤ y at hy
      change x+y ≤ 1 at h
      exact ⟨⟨hx,by change x ≤ 1; linarith⟩,⟨hy,by change y ≤ 1; linarith⟩⟩
  · let U : Set Plane := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1+p.2 < 1}
    have op : IsOpen U := by
      change IsOpen ({p : Plane | 0 < p.1} ∩ ({p : Plane | 0 < p.2} ∩ {p : Plane | p.1+p.2 < 1}))
      exact (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
    have sub : U ⊆ triangle := fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.le⟩
    exact ⟨(1/4,1/4),interior_maximal sub op (by norm_num [U])⟩
  · rintro ⟨⟨x,y⟩,c⟩
    have H := ((c (0,0)).mp (by norm_num [triangle])).2.2
    have X := ((c (1,0)).mp (by norm_num [triangle])).1
    have Y := ((c (0,1)).mp (by norm_num [triangle])).2.1
    simp only [Prod.fst_sub,Prod.snd_sub] at H X Y
    linarith

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "W" => (X × ℝ) × ℝ

private theorem tri_mem {p : W} (hp : p ∈ right X '' triangle) :
    p.1.1 = 0 ∧ 0 ≤ p.1.2 ∧ 0 ≤ p.2 ∧ p.1.2 + p.2 ≤ 1 := by
  obtain ⟨q,hq,rfl⟩ := hp
  exact ⟨rfl,hq⟩

/-- An idempotent splitting the triangle either kills its plane or
fixes that plane pointwise. -/
theorem triangle_mix {r : W →ₗ[ℝ] W} (id : ∀ p, r (r p) = r p)
    (h : Mix r (right X '' triangle)) :
    (∀ s z : ℝ, r ((0,s),z) = 0) ∨ ∀ s z : ℝ, r ((0,s),z) = ((0,s),z) := by
  let u : W := ((0,1),0)
  let v : W := ((0,0),1)
  have o : 0 ∈ right X '' triangle := ⟨0,by norm_num [triangle],map_zero _⟩
  have x : u ∈ right X '' triangle := ⟨(1,0),by norm_num [triangle],rfl⟩
  have y : v ∈ right X '' triangle := ⟨(0,1),by norm_num [triangle],rfl⟩
  have ru := h u x 0 o
  have rv := h v y 0 o
  have cu := h 0 o u x
  have cv := h 0 o v y
  simp only [sub_zero,zero_add,zero_sub,map_neg] at ru rv cu cv
  let a := (r u).1.2
  let b := (r v).2
  have U : r u = ((0,a),0) := by
    have k := (tri_mem cu).2.2.1
    change 0 ≤ 0 + -(r u).2 at k
    exact Prod.ext (Prod.ext (tri_mem ru).1 rfl)
      (show (r u).2 = 0 by linarith [(tri_mem ru).2.2.1])
  have V : r v = ((0,0),b) := by
    have k := (tri_mem cv).2.1
    change 0 ≤ 0 + -(r v).1.2 at k
    exact Prod.ext (Prod.ext (tri_mem rv).1
      (show (r v).1.2 = 0 by linarith [(tri_mem rv).2.1])) rfl
  have ab : b = a := by
    have k := (tri_mem (h v y u x)).2.2.2
    have l := (tri_mem (h u x v y)).2.2.2
    rw [map_sub,U,V] at k l
    change 1 + (0-a) + (0+(b-0)) ≤ 1 at k
    change 0 + (a-0) + (1+(0-b)) ≤ 1 at l
    linarith
  rw [ab] at V
  have form (s z : ℝ) : r ((0,s),z) = ((0,s*a),z*a) := by
    rw [show (((0:X),s),z) = s • u + z • v by simp [u,v],map_add,map_smul,map_smul,U,V]
    simp
  have eq := id u
  rw [U,form] at eq
  have k : a*a = a := congrArg (fun p : W => p.1.2) eq
  rcases mul_eq_zero.mp (show a*(a-1) = 0 by linarith) with z|w
  · exact Or.inl fun s t => by rw [form,z]; simp
  · exact Or.inr fun s t => by rw [form,sub_eq_zero.mp w]; simp

end Matheron.Fibre
