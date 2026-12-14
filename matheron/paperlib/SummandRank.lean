import MinkowskiSplit
import ProductCoordinates

open Set Metric Module
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K L P Q : Set E}

/-- The linear directions of a summand, independently of its translation. -/
def directions (P : Set E) : Submodule ℝ E := Submodule.span ℝ (P - P)

theorem directions_sup_of_sum (hK : Body K) (sum : K = P + Q) :
    directions P ⊔ directions Q = ⊤ := by
  obtain ⟨z,hz⟩ := hK.full.mono interior_subset
  rw [sum] at hz
  obtain ⟨p,hp,q,hq,rfl⟩ := hz
  let f := Homeomorph.subRight (p+q)
  have incl : f '' K ⊆ (directions P ⊔ directions Q : Submodule ℝ E) := by
    rintro _ ⟨x,hx,rfl⟩
    rw [sum] at hx
    obtain ⟨u,hu,v,hv,rfl⟩ := hx
    change u+v-(p+q) ∈ (directions P ⊔ directions Q : Submodule ℝ E)
    rw [show u+v-(p+q) = (u-p)+(v-q) by abel]
    exact Submodule.mem_sup.mpr ⟨u-p,Submodule.subset_span ⟨u,hu,p,hp,rfl⟩,
      v-q,Submodule.subset_span ⟨v,hv,q,hq,rfl⟩,rfl⟩
  apply Submodule.eq_top_of_nonempty_interior'
  apply Nonempty.mono (interior_mono incl)
  rw [← f.image_interior]
  exact hK.full.image f

theorem orthogonal_of_constant {u : E}
    (h : ∀ x ∈ P, ∀ y ∈ P, ⟪u,x⟫ = ⟪u,y⟫) : u ∈ (directions P)ᗮ := by
  let f := (innerSL ℝ u).toLinearMap
  have le : directions P ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    change ⟪u,x-y⟫ = 0
    rw [inner_sub_right,h x hx y hy,sub_self]
  exact ((directions P).mem_orthogonal' u).mpr fun _ hx => le hx

private theorem codim_two [FiniteDimensional ℝ E] {u v : E}
    (i : LinearIndependent ℝ ![u,v]) (hu : u ∈ (directions P)ᗮ)
    (hv : v ∈ (directions P)ᗮ) : finrank ℝ (directions P) + 2 ≤ finrank ℝ E := by
  have le : Submodule.span ℝ (range ![u,v]) ≤ (directions P)ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    fin_cases j
    · exact hu
    · exact hv
  have bound := Submodule.finrank_mono le
  rw [finrank_span_eq_card i,Fintype.card_fin] at bound
  exact (Nat.add_le_add_left bound _).trans_eq (directions P).finrank_add_finrank_orthogonal

private theorem summand_closed_convex (a : C(E,ℝ)) :
    IsClosed (summand a) ∧ Convex ℝ (summand a) := by
  have id : summand a = ⋂ u : E, {x : E | ⟪u,x⟫ ≤ a u} := by
    ext x
    simp only [summand,mem_ofPred_eq,mem_iInter,real_inner_comm x]
  rw [id]
  exact ⟨isClosed_iInter fun u => isClosed_le (innerSL ℝ u).continuous continuous_const,
    convex_iInter fun u => convex_halfSpace_le (innerSL ℝ u).toLinearMap.isLinear _⟩

private theorem summand_compact (hK : Body K) (sum : K = P + Q) (cl : IsClosed P) :
    IsCompact P := by
  obtain ⟨z,hz⟩ := hK.full.mono interior_subset
  rw [sum] at hz
  obtain ⟨_,_,q,hq,_⟩ := hz
  apply (hK.compact.image (continuous_id.sub (continuous_const (y := q)))).of_isClosed_subset cl
  intro x hx
  exact ⟨x+q,sum.symm ▸ (show x+q ∈ P+Q from ⟨x,hx,q,hq,rfl⟩),add_sub_cancel_right x q⟩

omit [InnerProductSpace ℝ E] in
/-- Symmetry of either summand makes the ambiguity trivial, even for
summands whose direction spaces meet. -/
private theorem asymmetric_summands (bad : ¬ Equivalent K L) (sum : K = P + Q) (diff : L = P - Q) :
    ¬ HasCentre P ∧ ¬ HasCentre Q := by
  rw [sum,diff] at bad
  constructor
  · rintro ⟨c,hc⟩
    apply bad
    refine Or.inr ⟨c,fun x => ⟨?_,?_⟩⟩
    · rintro ⟨p,hp,q,hq,rfl⟩
      exact ⟨c-p,(hc p).mp hp,q,hq,by change c - p - q = c - (p + q); abel⟩
    · rintro ⟨p,hp,q,hq,e⟩
      exact ⟨c-p,(hc p).mp hp,q,hq,by
        change p - q = c - x at e
        change c - p + q = x
        rw [← sub_sub_cancel c x,← e]; abel⟩
  · rintro ⟨c,hc⟩
    apply bad
    refine Or.inl ⟨-c,fun x => ⟨?_,?_⟩⟩
    · rintro ⟨p,hp,q,hq,rfl⟩
      exact ⟨p,hp,c-q,(hc q).mp hq,by change p - (c - q) = p + q + -c; abel⟩
    · rintro ⟨p,hp,q,hq,e⟩
      exact ⟨p,hp,c-q,(hc q).mp hq,by
        change p - q = x + -c at e
        change p + (c - q) = x
        rw [← add_sub_cancel_right x (-c),← e]; abel⟩

/-- Compactness, convexity and asymmetry for both summands in a
nontrivial sum/difference representation. -/
theorem summand_data (hK : Body K) (bad : ¬ Equivalent K L) {a b : C(E,ℝ)}
    (sum : K = summand a + summand b) (diff : L = summand a - summand b) :
    (IsCompact (summand a) ∧ Convex ℝ (summand a) ∧ ¬ HasCentre (summand a)) ∧
    (IsCompact (summand b) ∧ Convex ℝ (summand b) ∧ ¬ HasCentre (summand b)) := by
  obtain ⟨na,nb⟩ := asymmetric_summands bad sum diff
  obtain ⟨ca,va⟩ := summand_closed_convex a
  obtain ⟨cb,vb⟩ := summand_closed_convex b
  exact ⟨⟨summand_compact hK sum ca,va,na⟩,⟨summand_compact hK (sum.trans (add_comm _ _)) cb,vb,nb⟩⟩

/-- Both summands are genuine compact convex sets without a centre, in
their respective affine spans. The two sign classes give two independent
normals perpendicular to each summand. -/
structure AmbiguousSplit (K L P Q : Set E) : Prop where
  sum : K = P + Q
  diff : L = P - Q
  left : IsCompact P ∧ Convex ℝ P ∧ ¬ HasCentre P
  right : IsCompact Q ∧ Convex ℝ Q ∧ ¬ HasCentre Q
  full : directions P ⊔ directions Q = ⊤
  rankP : finrank ℝ (directions P) + 2 ≤ finrank ℝ E
  rankQ : finrank ℝ (directions Q) + 2 ≤ finrank ℝ E

/-- Every representation of a nontrivial pair by compact convex
summands of dimensions at least three meeting in a line has the
codimension bounds needed by the induction step. -/
theorem AmbiguousSplit.of_line [FiniteDimensional ℝ E] (hK : Body K)
    (bad : ¬ Equivalent K L) (sum : K = P+Q) (diff : L = P-Q)
    (cp : IsCompact P) (vp : Convex ℝ P) (cq : IsCompact Q) (vq : Convex ℝ Q)
    (line : finrank ℝ (directions P ⊓ directions Q : Submodule ℝ E) = 1)
    (rp : 3 ≤ finrank ℝ (directions P)) (rq : 3 ≤ finrank ℝ (directions Q)) :
    AmbiguousSplit K L P Q := by
  have full := directions_sup_of_sum hK sum
  have rank := Submodule.finrank_sup_add_finrank_inf_eq (directions P) (directions Q)
  rw [full,finrank_top,line] at rank
  obtain ⟨a,b⟩ := asymmetric_summands bad sum diff
  exact ⟨sum,diff,⟨cp,vp,a⟩,⟨cq,vq,b⟩,full,by omega,by omega⟩

/-- A centre of the shadow would interpolate all support midpoints
in directions annihilating the kernel of the projection. -/
private theorem asymmetric_shadow (hK : Body K) {U : Set E} (S : Submodule ℝ E)
    (miss : ∀ p : E, ∃ u ∈ U, midSupport K u ≠ ⟪u,p⟫)
    (flat : ∀ u ∈ U, u ∈ Sᗮ) : ¬ HasCentre (S.mkQ '' K) := by
  rintro ⟨c,hc⟩
  obtain ⟨w,rfl⟩ := S.mkQ_surjective c
  obtain ⟨u,hu,ne⟩ := miss ((2:ℝ)⁻¹ • w)
  have partner (x) (hx : x ∈ K) : ∃ y ∈ K, ⟪u,y⟫ = ⟪u,w⟫ - ⟪u,x⟫ := by
    obtain ⟨y,hy,h⟩ := (hc _).mp (mem_image_of_mem S.mkQ hx)
    have mem : y-(w-x) ∈ S := by
      apply (Submodule.Quotient.mk_eq_zero S).mp
      change S.mkQ (y-(w-x)) = 0
      rw [map_sub,map_sub,h,sub_self]
    have z := (S.mem_orthogonal' u).mp (flat u hu) _ mem
    rw [inner_sub_right,inner_sub_right] at z
    exact ⟨y,hy,sub_eq_zero.mp z⟩
  obtain ⟨x,hx,a,_⟩ := hK.max_support 0 u
  obtain ⟨y,hy,b,_⟩ := hK.max_support 0 (-u)
  obtain ⟨s,hs,r⟩ := partner x hx
  obtain ⟨t,ht,v⟩ := partner y hy
  have lo := hK.le_support 0 (-u) hs
  have hi := hK.le_support 0 u ht
  apply ne
  simp only [midSupport,sub_zero,inner_neg_left,real_inner_smul_right] at a b lo hi ⊢
  linarith

theorem ranked_of_contacts [FiniteDimensional ℝ E] (hK : Body K) (bad : ¬ Equivalent K L)
    {U T : Set E} {a b : C(E,ℝ)} (cross : CrossContacts K U T)
    (sum : K = summand a + summand b) (diff : L = summand a - summand b)
    (l : ∀ u ∈ U, ∀ x ∈ summand b, ∀ y ∈ summand b, ⟪u,x⟫ = ⟪u,y⟫)
    (r : ∀ u ∈ T, ∀ x ∈ summand a, ∀ y ∈ summand a, ⟪u,x⟫ = ⟪u,y⟫) :
    AmbiguousSplit K L (summand a) (summand b) ∧
      ¬ HasCentre ((directions (summand b)).mkQ '' K) ∧
      ¬ HasCentre ((directions (summand a)).mkQ '' K) := by
  obtain ⟨u,hu,v,hv,x,hx,y,hy,i⟩ := (cross.mixed hK).independent
  obtain ⟨p,q⟩ := summand_data hK bad sum diff
  refine ⟨⟨sum,diff,p,q,directions_sup_of_sum hK sum,?_,?_⟩,
    asymmetric_shadow (U := U) hK _ (fun z => (cross.miss z).1) (fun w hw => orthogonal_of_constant (l w hw)),
    asymmetric_shadow (U := T) hK _ (fun z => (cross.miss z).2) (fun w hw => orthogonal_of_constant (r w hw))⟩
  · have j := i.comp ![1,3] (by decide : Function.Injective (![1,3] : Fin 2 → Fin 4))
    exact codim_two (by convert j using 1; ext k; fin_cases k <;> rfl)
      (orthogonal_of_constant (r y hy)) (orthogonal_of_constant (r x hx))
  · have j := i.comp ![0,2] (by decide : Function.Injective (![0,2] : Fin 2 → Fin 4))
    exact codim_two (by convert j using 1; ext k; fin_cases k <;> rfl)
      (orthogonal_of_constant (l v hv)) (orthogonal_of_constant (l u hu))

/-- Both horizontal bases in the split supplied by the normal classes
are asymmetric, even after quotienting by the opposite directions. -/
theorem ranked_split_bases {n : ℕ} {K L : Set (EuclideanSpace ℝ (Fin n))} (hn : 2 ≤ n)
    (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (bad : ¬ Equivalent K L) : ∃ P Q, AmbiguousSplit K L P Q ∧
      ¬ HasCentre ((directions Q).mkQ '' K) ∧ ¬ HasCentre ((directions P).mkQ '' K) := by
  obtain ⟨U,T,a,b,_,_,cross,sum,diff,l,r⟩ := covariogram_split hn hK hL eq bad
  exact ⟨_,_,ranked_of_contacts hK bad cross sum diff l r⟩

theorem ranked_split {n : ℕ} {K L : Set (EuclideanSpace ℝ (Fin n))} (hn : 2 ≤ n)
    (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (bad : ¬ Equivalent K L) : ∃ P Q, AmbiguousSplit K L P Q := by
  obtain ⟨P,Q,h,_⟩ := ranked_split_bases hn hK hL eq bad
  exact ⟨P,Q,h⟩

theorem AmbiguousSplit.rank [FiniteDimensional ℝ E] (h : AmbiguousSplit K L P Q) :
    finrank ℝ E + finrank ℝ (directions P ⊓ directions Q : Submodule ℝ E) =
      finrank ℝ (directions P) + finrank ℝ (directions Q) := by
  have t := Submodule.finrank_sup_add_finrank_inf_eq (directions P) (directions Q)
  rw [h.full,finrank_top] at t
  exact t

theorem AmbiguousSplit.intersection [FiniteDimensional ℝ E] (h : AmbiguousSplit K L P Q) :
    finrank ℝ (directions P ⊓ directions Q : Submodule ℝ E) + 4 ≤ finrank ℝ E := by
  have p := h.rankP
  have q := h.rankQ
  have r := h.rank
  omega

/-- Only one obstruction survives the rank count in dimension five. -/
theorem split_five {K L : Set (EuclideanSpace ℝ (Fin 5))}
    (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L) :
    ∃ P Q, AmbiguousSplit K L P Q ∧
      ((Disjoint (directions P) (directions Q) ∧
        ((finrank ℝ (directions P) = 2 ∧ finrank ℝ (directions Q) = 3) ∨
         (finrank ℝ (directions P) = 3 ∧ finrank ℝ (directions Q) = 2))) ∨
       (finrank ℝ (directions P) = 3 ∧ finrank ℝ (directions Q) = 3 ∧
        finrank ℝ (directions P ⊓ directions Q : Submodule ℝ _) = 1)) := by
  obtain ⟨P,Q,h⟩ := ranked_split (by decide) hK hL eq bad
  refine ⟨P,Q,h,?_⟩
  have p := h.rankP
  have q := h.rankQ
  have r := h.rank
  simp only [finrank_euclideanSpace_fin] at p q r
  rw [disjoint_iff,← Submodule.finrank_eq_zero]
  omega

end Matheron
