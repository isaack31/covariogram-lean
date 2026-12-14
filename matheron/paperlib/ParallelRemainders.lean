import Reassignment

open Set Module
open scoped Pointwise
noncomputable section
namespace Matheron
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {K L P Q C : Set E₆}

/-- After removing the same symmetric set C, each section is supported
on a translate of a single line. Both the location and length can vary,
and the remaining interval can degenerate to a point. -/
def ParallelRemainders (P Q : Set E₆) : Prop :=
  ∃ (C : Set E₆) (S : Submodule ℝ E₆), 0 ∈ C ∧ IsCompact C ∧ Convex ℝ C ∧
    -C = C ∧ C ⊆ directions Q ∧ finrank ℝ S ≤ 1 ∧
    ∀ x ∈ P, ∃ F : Set E₆, IsCompact F ∧ Convex ℝ F ∧ F-F ⊆ S ∧
      {z | z ∈ P ∧ z-x ∈ directions Q} = F+C

private def erosion (P C : Set E₆) : Set E₆ := {u | ∀ w ∈ C, u+w ∈ P}

private theorem erosion_body (k : IsCompact P) (v : Convex ℝ P) (c : 0 ∈ C) :
    IsCompact (erosion P C) ∧ Convex ℝ (erosion P C) := by
  constructor
  · have eq : erosion P C = ⋂ w ∈ C, (fun u => u+w) ⁻¹' P := by
      ext x
      simp [erosion]
    refine k.of_isClosed_subset ?_ (fun _ hx => by simpa using hx 0 c)
    rw [eq]
    exact isClosed_biInter fun w _ => k.isClosed.preimage (continuous_id.add continuous_const)
  · intro x hx y hy a b ha hb e w hw
    have j := v (hx w hw) (hy w hw) ha hb e
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,e,one_smul] at j
    exact j

theorem ParallelRemainders.removable (h : ParallelRemainders P Q)
    (k : IsCompact P) (v : Convex ℝ P) (n : P.Nonempty)
    (rank : finrank ℝ (directions Q) = 4) : Removable P Q := by
  obtain ⟨C,S,c,kc,vc,sym,inc,small,test⟩ := h
  let R := erosion P C
  obtain ⟨kr,vr⟩ := erosion_body k v c
  have split : P = R+C := by
    ext x
    constructor
    · intro hx
      obtain ⟨F,_,_,_,e⟩ := test x hx
      have j : x ∈ F+C := by rw [← e];exact ⟨hx,by simp⟩
      obtain ⟨a,ha,b,hb,ab⟩ := j
      refine ⟨a,?_,b,hb,ab⟩
      intro z hz
      have m : a+z ∈ F+C := ⟨a,ha,z,hz,rfl⟩
      rw [← e] at m
      exact m.1
    · rintro ⟨a,ha,b,hb,rfl⟩
      exact ha b hb
  have rn : R.Nonempty := by
    rw [split] at n
    obtain ⟨_,u,hu,_⟩ := n
    exact ⟨u,hu⟩
  have le : directions R ⊓ directions Q ≤ S := by
    rintro x ⟨xr,xq⟩
    obtain ⟨r,hr,u,hu,y,hy,e⟩ := secant_of_directions vr rn xr
    change u-y = r • x at e
    obtain ⟨F,kf,vf,dim,j⟩ := test y (by simpa using hy 0 c)
    have mem (a) (ha : a ∈ R) (d : a-y ∈ directions Q) : a ∈ F := by
      apply Fibre.cancel_subset kf vf kc ⟨0,c⟩ (C := {a}) _ (mem_singleton _)
      rw [← j]
      rintro _ ⟨b,hb,w,hw,rfl⟩
      rw [mem_singleton_iff.mp hb]
      refine ⟨ha w hw,?_⟩
      rw [show a+w-y = a-y+w by abel]
      exact (directions Q).add_mem d (inc hw)
    have um := mem u hu (by rw [e];exact (directions Q).smul_mem _ xq)
    have m : r • x ∈ S := dim ⟨u,um,y,mem y hy (by simp),e⟩
    exact (S.smul_mem_iff hr.ne').mp m
  have bound := (Submodule.finrank_mono le).trans small
  have top := Submodule.finrank_le (directions R ⊔ directions Q)
  rw [finrank_euclideanSpace_fin] at top
  have count := Submodule.finrank_sup_add_finrank_inf_eq (directions R) (directions Q)
  exact ⟨R,C,kr,vr,kc,vc,sym,inc,split,by omega⟩

/-- In a first exception the sections of neither summand can have
parallel remainders after subtraction of a fixed symmetric set. -/
theorem IrreducibleOverlap.no_parallel (h : IrreducibleOverlap K L P Q)
    (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (bad : ¬ Equivalent K L) : ¬ ParallelRemainders P Q ∧ ¬ ParallelRemainders Q P := by
  have a := h.plane.1
  obtain ⟨x,hx⟩ := hK.full.mono interior_subset
  rw [a.sum] at hx
  obtain ⟨p,hp,q,hq,_⟩ := hx
  obtain ⟨r,s⟩ := h.no_removal hK hL eq bad
  exact ⟨fun f => r (f.removable a.left.1 a.left.2.1 ⟨p,hp⟩ h.plane.2.2.1),
    fun f => s (f.removable a.right.1 a.right.2.1 ⟨q,hq⟩ h.plane.2.1)⟩

end Matheron
