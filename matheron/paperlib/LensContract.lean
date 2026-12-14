import LensTilt
import LensLayers
import LensReflection

open Set Filter MeasureTheory
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

variable {D S : Set Base} {r : Base → ℝ}

variable {o : Base}

private theorem first_max {H : ℝ → ℝ} (h : Continuous H) (p : H 0 < H 1) :
    ∃ s > 0, ∀ a ∈ Ioo (0:ℝ) 1, H (s*a) < H s := by
  obtain ⟨u,hu,top⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) h.continuousOn
  have k : IsCompact (Icc 0 1 ∩ H ⁻¹' {H u}) :=
    isCompact_Icc.inter_preimage h.continuousOn isClosed_singleton
  obtain ⟨s,⟨hs,e⟩,first⟩ := k.exists_isMinOn ⟨u,hu,rfl⟩ continuousOn_id
  change H s = H u at e
  have z : 0 < s := by
    refine lt_of_le_of_ne hs.1 ?_
    intro eq
    rw [eq,e] at p
    exact p.not_ge (top (right_mem_Icc.mpr zero_le_one))
  refine ⟨s,z,fun a ha => ?_⟩
  have lt : s*a < s := mul_lt_of_lt_one_right z ha.2
  have mem : s*a ∈ Icc (0:ℝ) 1 := ⟨(mul_pos z ha.1).le,lt.le.trans hs.2⟩
  rw [e]
  exact lt_of_le_of_ne (top mem) (fun d => lt.not_ge (first ⟨mem,d⟩))

private theorem first_le (h : FirstRatio D r) (k : IsCompact D) (full : (interior D).Nonempty)
    (c : ContinuousOn r D) (nc : ∃ x ∈ D, ∃ y ∈ D, r x ≠ r y)
    (levels : ContractingLevels D r o) (l : RealTest) :
    (∫ x in D, Real.exp (l (x-o))) ≤ ∫ x in D, Real.exp (-l (x-o)) := by
  obtain ⟨m,M,bounds,scale⟩ := levels
  have lt : m < M := by
    obtain ⟨x,hx,y,hy,d⟩ := nc
    obtain ⟨i,j⟩ := bounds x hx
    obtain ⟨u,v⟩ := bounds y hy
    by_contra! e
    exact d (by linarith)
  let Z := massAt D o l
  let H (t : ℝ) := Z t / Z (-t)
  have p := massAt_pos k full o l
  have ct := massAt_continuous k o l
  have ch : Continuous H := ct.div (ct.comp continuous_neg) (fun _ => (p _).ne')
  by_contra! bad
  have cmp : H 0 < H 1 := by
    have d : Z (-1) < Z 1 := by simpa [Z,massAt] using bad
    unfold H
    rw [neg_zero,div_self (show Z 0 ≠ 0 from (p _).ne')]
    exact (one_lt_div (p _)).mpr d
  obtain ⟨s,_,first⟩ := first_max ch cmp
  let w (x : Base) := H s * Real.exp ((-s)*l (x-o)) - Real.exp (s*l (x-o))
  have cw : Continuous w := by unfold w;fun_prop
  have strict : 0 < ∫ x in D, (r x-m)*w x := by
    apply layers_pos k c bounds lt cw
    intro t ht
    obtain ⟨a,ha,e⟩ := scale t ht
    rw [e]
    apply contracting_integral_pos k ha.1
    have id (x) : w (o+a • (x-o)) =
        H s * Real.exp ((-(s*a))*l (x-o)) - Real.exp (s*a*l (x-o)) := by
      unfold w
      rw [add_sub_cancel_left,map_smul,smul_eq_mul,← mul_assoc,← mul_assoc,neg_mul]
    simp_rw [id]
    have i (u : ℝ) : IntegrableOn (fun x => Real.exp (u*l (x-o))) D :=
      (show Continuous (fun x => Real.exp (u*l (x-o))) by fun_prop).continuousOn.integrableOn_compact k
    rw [integral_sub ((i _).const_mul _) (i _),integral_const_mul,sub_pos]
    exact (div_lt_iff₀ (p _)).mp (first a ha)
  exact strict.ne' (h.orthogonal k full c o l s m)

/-- Homothetic superlevel sets permit flat tops and require only parity
of the first real ratio. No concavity or boundary regularity is used. -/
theorem FirstRatio.contracting (h : FirstRatio D r) (k : IsCompact D) (b : Convex ℝ D)
    (full : (interior D).Nonempty) (c : ContinuousOn r D)
    (nc : ∃ x ∈ D, ∃ y ∈ D, r x ≠ r y) (levels : ContractingLevels D r o) :
    CommonCentre D r o := by
  have eq := symmetric_of_centred_transform k b full o (fun l =>
    le_antisymm (first_le h k full c nc levels l) (by
      simpa using first_le h k full c nc levels (-l)))
  obtain ⟨m,M,bounds,scale⟩ := levels
  have le (x) (hx : x ∈ D) : r x ≤ r (o+o-x) := by
    by_contra! bad
    obtain ⟨t,i,j⟩ := exists_between bad
    obtain ⟨a,_,s⟩ := scale t ⟨lt_of_le_of_lt (bounds _ ((eq x).mp hx)).1 i,
      j.trans_le (bounds x hx).2⟩
    have mem : x ∈ {y ∈ D | t ≤ r y} := ⟨hx,j.le⟩
    rw [s] at mem
    obtain ⟨y,hy,rfl⟩ := mem
    apply i.not_ge
    suffices z : o+o-(o+a • (y-o)) ∈ {z ∈ D | t ≤ r z} from z.2
    rw [s]
    exact ⟨o+o-y,(eq y).mp hy,by simp only [smul_sub,smul_add];abel⟩
  refine ⟨eq,fun x hx => le_antisymm ?_ (le x hx)⟩
  simpa using le _ ((eq x).mp hx)

theorem PlanarCase.not_contracting (h : PlanarCase D r) (o : Base) :
    ¬ ContractingLevels D r o := by
  intro l
  obtain ⟨x,hx,y,hy,_,_,ne,_⟩ := h.varies
  have p := h.parity.firstRatio h.compact h.full
  exact h.asymmetric ⟨o+o,(p.contracting h.compact h.concave.1 h.full h.continuous
    ⟨x,interior_subset hx,y,interior_subset hy,ne⟩ l).1⟩

end Matheron.Fibre.Modes.Horizontal
