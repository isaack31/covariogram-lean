import Shifts
import Mathlib.Analysis.Convex.Cone.Extension

open Set
open scoped RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Sublinear growth functions need not be nonnegative or even. -/
structure SublinearRate (a : C(E, ℝ)) : Prop where
  scale : ∀ t : ℝ, 0 < t → ∀ u, a (t • u) = t * a u
  add : ∀ u v, a (u + v) ≤ a u + a v

/-- All vectors dominated by the proposed support function. -/
def summand (a : C(E, ℝ)) : Set E := {x | ∀ u, ⟪x,u⟫ ≤ a u}

variable {a b : C(E, ℝ)} {K L : Set E}

theorem SublinearRate.zero (h : SublinearRate a) : a 0 = 0 := by
  have e := h.scale 2 (by norm_num) 0
  rw [smul_zero] at e
  linarith

theorem SublinearRate.width (h : SublinearRate a) (u : E) : 0 ≤ a u + a (-u) := by
  simpa only [add_neg_cancel,h.zero] using h.add u (-u)

theorem SublinearRate.flip (h : SublinearRate a) : SublinearRate (reflect a) := by
  constructor
  · intro t ht u
    simpa only [reflect_apply, smul_neg] using h.scale t ht (-u)
  · intro u v
    simpa only [reflect_apply, neg_add] using h.add (-u) (-v)

theorem summand_reflect (a : C(E, ℝ)) : summand (reflect a) = -summand a := by
  ext x
  change (∀ u, ⟪x,u⟫ ≤ a (-u)) ↔ ∀ u, ⟪-x,u⟫ ≤ a u
  constructor <;> intro h u <;> simpa using h (-u)

theorem summand_constant {u : E} (zero : a u + a (-u) = 0) {x : E} (hx : x ∈ summand a) :
    ⟪u,x⟫ = a u := by
  have lo := hx (-u)
  rw [inner_neg_right] at lo
  rw [real_inner_comm]
  exact le_antisymm (hx u) (by linarith)

variable [FiniteDimensional ℝ E]

/-- Extend the evaluation by x on the diagonal, dominated by a(u)+b(v).
Restricting to the two axes splits x into a pair of dominated vectors. -/
private theorem split_point (ha : SublinearRate a) (hb : SublinearRate b) (x : E)
    (bound : ∀ u, ⟪x,u⟫ ≤ a u + b u) : x ∈ summand a + summand b := by
  let diag : Submodule ℝ (E × E) := LinearMap.ker (LinearMap.fst ℝ E E - LinearMap.snd ℝ E E)
  let f := ((innerSL ℝ x).toLinearMap.comp (LinearMap.fst ℝ E E)).toPMap diag
  let N := fun p : E × E => a p.1 + b p.2
  have hom (t : ℝ) (ht : 0 < t) (p : E × E) : N (t • p) = t * N p := by
    change a (t • p.1) + b (t • p.2) = t * (a p.1 + b p.2)
    rw [ha.scale t ht,hb.scale t ht,mul_add]
  have sub (p q : E × E) : N (p+q) ≤ N p + N q := by
    change a (p.1+q.1) + b (p.2+q.2) ≤ a p.1 + b p.2 + (a q.1 + b q.2)
    linarith only [ha.add p.1 q.1, hb.add p.2 q.2]
  have bd (p : f.domain) : f p ≤ N p.val := by
    have e : p.val.1 - p.val.2 = 0 := p.property
    change ⟪x,p.val.1⟫ ≤ a p.val.1 + b p.val.2
    rw [sub_eq_zero.mp e]
    exact bound _
  obtain ⟨g,agree,le⟩ := exists_extension_of_le_sublinear f N hom sub bd
  let vec (i : E →ₗ[ℝ] E × E) :=
    (InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap (g.comp i))
  have ev (i : E →ₗ[ℝ] E × E) (u : E) : ⟪vec i,u⟫ = g (i u) := by
    unfold vec
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  refine ⟨vec (LinearMap.inl ℝ E E), ?_, vec (LinearMap.inr ℝ E E), ?_, ?_⟩
  · intro u
    rw [ev]
    simpa only [N,hb.zero,add_zero,LinearMap.inl_apply] using le (u,0)
  · intro u
    rw [ev]
    simpa only [N,ha.zero,zero_add,LinearMap.inr_apply] using le (0,u)
  · apply ext_inner_right ℝ
    intro u
    rw [inner_add_left,ev,ev,← map_add]
    have e := agree ⟨(u,u),show u-u=0 from sub_self _⟩
    change g (u,u) = ⟪x,u⟫ at e
    simpa using e

theorem Body.sum_of_rates (hK : Body K) (ha : SublinearRate a) (hb : SublinearRate b)
    (eq : ∀ u, hK.support 0 u = a u + b u) : K = summand a + summand b := by
  apply Subset.antisymm
  · intro x hx
    apply split_point ha hb
    intro u
    rw [← eq, real_inner_comm]
    simpa [Body.support] using hK.le_support 0 u hx
  · rintro _ ⟨p,hp,q,hq,rfl⟩
    apply hK.mem_of_le_support
    intro u
    rw [inner_add_left,eq]
    exact add_le_add (hp u) (hq u)

theorem Body.diff_of_rates (hL : Body L) (ha : SublinearRate a) (hb : SublinearRate b)
    (eq : ∀ u, hL.support 0 u = a u + b (-u)) : L = summand a - summand b := by
  rw [hL.sum_of_rates ha hb.flip eq,summand_reflect,sub_eq_add_neg]

end Matheron
