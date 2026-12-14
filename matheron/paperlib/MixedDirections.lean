import Reduction

open MeasureTheory Set Metric Submodule
open scoped RealInnerProductSpace
noncomputable section
namespace Matheron

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {K L : Set E}

/-- Signed middle of the two supporting hyperplanes, in direction u. -/
def midSupport (K : Set E) (u : E) : ℝ :=
  (supportValue K 0 u - supportValue K 0 (-u)) / 2

private theorem support_sum (hK : Body K) {u v : E} (h : Contact K 0 u v)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    supportValue K 0 (s • u + t • v) = s * supportValue K 0 u + t * supportValue K 0 v := by
  obtain ⟨x,hx,a,b⟩ := h
  obtain ⟨y,hy,e,_⟩ := hK.max_support 0 (s • u + t • v)
  have f := hK.le_support 0 (s • u + t • v) hx
  simp only [inner_add_left, real_inner_smul_left, a, b] at f e
  exact le_antisymm (e.trans_le (add_le_add (mul_le_mul_of_nonneg_left (hK.le_support 0 u hy) hs)
    (mul_le_mul_of_nonneg_left (hK.le_support 0 v hy) ht))) f

private theorem mid_cone (hK : Body K) {u v : E} (pp : Contact K 0 u v)
    (mm : Contact K 0 (-u) (-v)) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    midSupport K (s • u + t • v) = s * midSupport K u + t * midSupport K v := by
  unfold midSupport
  rw [support_sum hK pp hs ht, neg_add, ← smul_neg, ← smul_neg, support_sum hK mm hs ht]
  ring

@[simp] theorem midSupport_neg (K : Set E) (u : E) : midSupport K (-u) = -midSupport K u := by
  simp [midSupport]
  ring

/-- All four contacts make the middle coordinate linear on a mixed plane. -/
theorem midSupport_mixed (hK : Body K) {u v : E} (pp : Contact K 0 u v)
    (pm : Contact K 0 u (-v)) (mp : Contact K 0 (-u) v) (mm : Contact K 0 (-u) (-v))
    (s t : ℝ) :
    midSupport K (s • u + t • v) = s * midSupport K u + t * midSupport K v := by
  rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht
  · exact mid_cone hK pp mm hs ht
  · simpa using mid_cone hK pm (by simpa using mp) hs (neg_nonneg.mpr ht)
  · simpa using mid_cone hK mp (by simpa using pm) (neg_nonneg.mpr hs) ht
  · simpa using mid_cone hK mm (by simpa using pp) (neg_nonneg.mpr hs) (neg_nonneg.mpr ht)

/-- Neither class can be fitted by a linear functional. On every mixed
plane, however, the same function is linear. -/
structure MixedPlanes (m : E → ℝ) (A B : Set E) : Prop where
  miss : ∀ p : E, (∃ a ∈ A, m a ≠ ⟪a,p⟫) ∧ (∃ b ∈ B, m b ≠ ⟪b,p⟫)
  pair : ∀ a ∈ A, ∀ b ∈ B, ∀ s t : ℝ, m (s • a + t • b) = s * m a + t * m b

variable [FiniteDimensional ℝ E]

/-- Adjust p in the orthogonal complement of P to prescribe one more value. -/
private theorem fit_one (P : Submodule ℝ E) (p u : E) (hu : u ∉ P) (r : ℝ) :
    ∃ q : E, ⟪u,q⟫ = r ∧ ∀ x ∈ P, ⟪x,q⟫ = ⟪x,p⟫ := by
  obtain ⟨w, hw, v, hv, e⟩ := P.exists_add_mem_mem_orthogonal u
  have nz : v ≠ 0 := by
    rintro rfl
    exact hu (by simpa [e] using hw)
  have orth := (P.mem_orthogonal v).mp hv
  have pos : ⟪u,v⟫ ≠ 0 := by
    rw [e, inner_add_left, orth w hw, zero_add]
    exact (real_inner_self_pos.mpr nz).ne'
  refine ⟨p + ((r - ⟪u,p⟫) / ⟪u,v⟫) • v, ?_, ?_⟩
  · rw [inner_add_right, real_inner_smul_right, div_mul_cancel₀ _ pos, add_sub_cancel]
  · intro x hx
    rw [inner_add_right, real_inner_smul_right, orth x hx, mul_zero, add_zero]

/-- A mixed basis of four directions. The last exclusion uses only the
two decompositions of d - y • b as a sum of one vector of each class. -/
theorem MixedPlanes.independent {m : E → ℝ} {A B : Set E} (h : MixedPlanes m A B) :
    ∃ a ∈ A, ∃ d ∈ A, ∃ b ∈ B, ∃ c ∈ B, LinearIndependent ℝ ![d,c,a,b] := by
  obtain ⟨⟨a₀, ha₀, _⟩, b, hb, eb⟩ := h.miss 0
  have bn : b ≠ 0 := by
    intro e
    apply eb
    simpa [e] using h.pair a₀ ha₀ b hb 0 0
  obtain ⟨p, pb, _⟩ := fit_one ⊥ 0 b (by simpa using bn) (m b)
  obtain ⟨a, ha, ea⟩ := (h.miss p).1
  have an : a ∉ span ℝ ({b} : Set E) := by
    intro mem
    obtain ⟨t, e⟩ := mem_span_singleton.mp mem
    apply ea
    rw [← e, real_inner_smul_left, pb]
    simpa using h.pair a ha b hb 0 t
  obtain ⟨q, qa, keep⟩ := fit_one _ p _ an (m a)
  have qb := (keep b (subset_span (by simp))).trans pb
  obtain ⟨c, hc, ec⟩ := (h.miss q).2
  have cn : c ∉ span ℝ ({a,b} : Set E) := by
    intro mem
    obtain ⟨s,t,e⟩ := mem_span_pair.mp mem
    apply ec
    rw [← e, h.pair a ha b hb, inner_add_left, real_inner_smul_left, real_inner_smul_left, qa, qb]
  obtain ⟨r, rc, fix⟩ := fit_one _ q _ cn (m c)
  have ra := (fix a (subset_span (by simp))).trans qa
  have rb := (fix b (subset_span (by simp))).trans qb
  obtain ⟨d, hd, ed⟩ := (h.miss r).1
  have dn : d ∉ span ℝ ({c,a,b} : Set E) := by
    intro mem
    obtain ⟨z,w,hw,e⟩ := mem_span_insert.mp mem
    obtain ⟨x,y,rfl⟩ := mem_span_pair.mp hw
    have swap : (1 : ℝ) • d + (-y) • b = x • a + z • c := by rw [e]; module
    have identity := congrArg m swap
    rw [h.pair d hd b hb, h.pair a ha c hc] at identity
    apply ed
    rw [e, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, ra, rb, rc]
    rw [e] at identity
    linarith only [identity]
  have i : LinearIndependent ℝ (fun _ : Fin 1 => b) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    simpa [Fin.sum_univ_one, smul_eq_zero, bn, Subsingleton.elim j 0] using hg
  have j := i.finCons (x := a) (by simpa [Set.range_const] using an)
  have k := j.finCons (x := c) (by simpa [Fin.range_cons, Set.range_const] using cn)
  refine ⟨a,ha,d,hd,b,hb,c,hc,?_⟩
  rw [show ![d,c,a,b] = Fin.cons d (Fin.cons c (Fin.cons a (fun _ : Fin 1 => b))) from by
    funext l
    fin_cases l <;> rfl]
  exact k.finCons (by simpa [Fin.range_cons, Set.range_const] using dn)

/-- Two antipodally closed families of unit normals, with every contact
across the two families and no common middle point within either one. -/
structure CrossContacts (K A B : Set E) : Prop where
  left : ∀ a ∈ A, ‖a‖ = 1 ∧ -a ∈ A
  right : ∀ b ∈ B, ‖b‖ = 1 ∧ -b ∈ B
  meet : ∀ a ∈ A, ∀ b ∈ B, Contact K 0 a b
  miss : ∀ p : E, (∃ a ∈ A, midSupport K a ≠ ⟪a,p⟫) ∧ (∃ b ∈ B, midSupport K b ≠ ⟪b,p⟫)

omit [FiniteDimensional ℝ E] in
theorem CrossContacts.mixed {A B : Set E} (h : CrossContacts K A B) (hK : Body K) :
    MixedPlanes (midSupport K) A B := by
  refine ⟨h.miss, ?_⟩
  intro a ha b hb
  have na := (h.left a ha).2
  have nb := (h.right b hb).2
  exact midSupport_mixed hK (h.meet a ha b hb) (h.meet a ha _ nb)
    (h.meet _ na b hb) (h.meet _ na _ nb)

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The profile is fixed once at the incentres. Only the test function
varies with p when we exclude linearity on each sign class. -/
theorem crossContacts_of_bridge (hK : Body K) (hL : Body L) (bridge : AnalyticBridge hK hL)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L) :
    ∃ A B, CrossContacts K A B := by
  obtain ⟨μ,ν,hm,hl,strict,data⟩ := bridge eq
  obtain ⟨_,c,hc⟩ := hK.inball
  obtain ⟨_,d,hd⟩ := hL.inball
  obtain ⟨τ,h,b⟩ := profiles_of_data hK hL eq hc hd
    ⟨evenTests_of_moments hK hL (data 0),data c d⟩
  let level (s : ℝ) := {u : E | ‖u‖ = 1 ∧ τ u = s}
  have closed (s : ℝ) (u : E) (hu : u ∈ level s) : ‖u‖ = 1 ∧ -u ∈ level s :=
    ⟨hu.1, by simpa using hu.1, (h.even u).trans hu.2⟩
  refine ⟨level 1, level (-1), closed _, closed _, ?_, ?_⟩
  · intro u hu v hv
    obtain ⟨z,hz,s,t⟩ := hK.contact_of_profile h.even b hu.1 hv.1 hu.2 hv.2
    simp only [inner_sub_right, hK.support_recenter c, sub_left_inj] at s t
    exact ⟨z, hz, by simpa using s, by simpa using t⟩
  · intro p
    have gap {u : E} (lt : hK.support p u < hK.support p (-u)) :
        midSupport K u ≠ ⟪u,p⟫ := by
      change supportValue K p u < supportValue K p (-u) at lt
      rw [hK.support_recenter p u, hK.support_recenter p (-u), inner_neg_left] at lt
      unfold midSupport
      linarith
    obtain ⟨s,t⟩ := strict (by simpa using congrFun eq 0) bad p
    obtain ⟨u,v,hu,hv,up,vn,a,e⟩ := h.directions _ s t
    exact ⟨⟨u,⟨hu,up⟩,gap a⟩,⟨v,⟨hv,vn⟩,gap e⟩⟩

end Matheron
