import ModelLines

/-! When the two projected models are adjacent edges, a translated
copy of one is a sweep of a point in a direction transverse to the
other. The transverse-sweep exclusion applies to that very copy. -/
open Set MeasureTheory Module Filter Matheron.Contact Matheron.Liu Matheron.FourRays
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (E ≃L[ℝ] (X × Y))
local notation "Pair" => ℝ × ℝ
variable {K L P Q : Set E} {W : Submodule ℝ E} {σ : E →ₗ[ℝ] W}
    {e e' : Frame} {R S : Set Y} {f g : V → ℂ}

section Edges
variable {U T : Set ↥W} {μ : ↥W ≃L[ℝ] Pair}

private theorem crossing (edges : AdjacentEdges μ U T) (body : Body (U+T)) (v : W) :
    ∃ (a b w : W) (B : Set ↥W),
      shifted U v = sweep {b} a 1 ∧ B = shifted (T+{b}) w ∧
      IsCompact B ∧ Convex ℝ B ∧ 0 ∈ B ∧ B.Nontrivial ∧
      0 < volume.real (sweep B a 1) ∧ a ∉ Submodule.span ℝ B := by
  obtain ⟨p,hp,q,hq,horiz,vert⟩ := edges
  let a := μ.symm (1,0)
  let B := shifted T q
  have ma : μ a = (1,0) := μ.apply_symm_apply _
  have hor (x : W) : x ∈ U ↔ ∃ r ∈ Icc (0:ℝ) 1, x = p+r • a := by
    constructor
    · intro hx
      have pt := mem_image_of_mem (fun z => μ z - μ p) hx
      rw [horiz] at pt
      have y : (μ x).2 - (μ p).2 = 0 := pt.2
      refine ⟨(μ x).1 - (μ p).1,pt.1,μ.injective ?_⟩
      rw [map_add,map_smul,ma]
      ext <;> simp [sub_eq_zero.mp y]
    · rintro ⟨r,hr,rfl⟩
      have h : (r,(0:ℝ)) ∈ (fun z => μ z - μ p) '' U := by rw [horiz]; exact ⟨hr,rfl⟩
      obtain ⟨x,hx,eq⟩ := h
      change μ x - μ p = (r,0) at eq
      have fe : μ x = μ (p+r • a) := by
        rw [map_add,map_smul,ma,← sub_add_cancel (μ x) (μ p),eq]
        simp [add_comm]
      rwa [← μ.injective fe]
  have axis : B = μ ⁻¹' (({0} : Set ℝ) ×ˢ Icc (0:ℝ) 1) := by
    have eq : μ '' B = ({0} : Set ℝ) ×ˢ Icc (0:ℝ) 1 := by
      unfold B shifted
      rw [image_image]
      simpa only [map_sub] using vert
    rw [← eq,preimage_image_eq _ μ.injective]
  have o : (0:W) ∈ B := ⟨q,hq,sub_self _⟩
  have b1 : μ.symm (0,1) ∈ B := by
    rw [axis,mem_preimage,μ.apply_symm_apply]
    exact ⟨rfl,zero_le_one,le_rfl⟩
  have ne : μ.symm (0,1) ≠ 0 := by
    intro eq
    have t := congrArg μ eq
    rw [μ.apply_symm_apply,map_zero] at t
    exact one_ne_zero (congrArg Prod.snd t)
  let b := p-v
  refine ⟨a,b,q+b,B,?_,?_,?_,?_,o,⟨_,b1,_,o,ne⟩,?_,?_⟩
  · ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨r,hr,rfl⟩ := (hor x).mp hx
      exact ⟨r,hr,mem_singleton_iff.mpr (show p+r • a-v-r • a = p-v by abel)⟩
    · rintro ⟨r,hr,he⟩
      have co : z-r • a = p-v := he
      exact ⟨p+r • a,(hor _).mpr ⟨r,hr,rfl⟩,show p+r • a-v = z by
        rw [show p+r • a-v = p-v+r • a by abel,← co,sub_add_cancel]⟩
  · unfold B shifted
    rw [add_singleton,image_image]
    simp only [add_sub_add_right_eq_sub]
  · rw [axis]
    exact μ.toHomeomorph.isCompact_preimage.mpr (isCompact_singleton.prod isCompact_Icc)
  · rw [axis]
    exact ((convex_singleton _).prod (convex_Icc _ _)).linear_preimage μ.toLinearEquiv.toLinearMap
  · have eq : sweep B a 1 = shifted (U+T) (p+q) := by
      ext z
      constructor
      · rintro ⟨r,hr,t,ht,hz⟩
        change t-q = z-r • a at hz
        refine ⟨(p+r • a)+t,⟨_,(hor _).mpr ⟨r,hr,rfl⟩,t,ht,rfl⟩,?_⟩
        change p+r • a+t-(p+q) = z
        rw [show p+r • a+t-(p+q) = t-q+r • a by abel,hz,sub_add_cancel]
      · rintro ⟨_,⟨x,hx,t,ht,rfl⟩,rfl⟩
        obtain ⟨r,hr,rfl⟩ := (hor x).mp hx
        exact ⟨r,hr,t,ht,show t-q = p+r • a+t-(p+q)-r • a by abel⟩
    rw [eq,shifted_volume]
    exact ENNReal.toReal_pos ((isOpen_interior.measure_pos volume body.full).trans_le
      (measure_mono interior_subset)).ne' body.compact.measure_lt_top.ne
  · let x := (LinearMap.fst ℝ ℝ ℝ).comp μ.toLinearEquiv.toLinearMap
    have sub : Submodule.span ℝ B ≤ LinearMap.ker x := by
      apply Submodule.span_le.mpr
      intro z hz
      rw [axis] at hz
      exact hz.1
    intro ha
    have h : (μ a).1 = 0 := sub ha
    rw [ma] at h
    exact one_ne_zero h

end Edges

private theorem not_adjacent_at
    {σ : E →ₗ[ℝ] ↥(commonPlane P Q)} {y : BaseContact K} {q : E}
    {U T : Set ↥(commonPlane P Q)} {v : commonPlane P Q}
    {μ : ↥(commonPlane P Q) ≃L[ℝ] Pair}
    (model : ModelAt Q P y σ T) (hv : sectionAt Q (commonPlane P Q) q = shifted U v)
    (run : NoCrossing P Q (frameBase y.frame) σ q)
    (body : Body (U+T)) (edges : AdjacentEdges μ U T) : False := by
  obtain ⟨a,b,w,B,eq,hb,kb,vb,o,two,area,trans⟩ := crossing edges body v
  obtain ⟨all,l,d,plus,minus⟩ := model.faces {b} (singleton_nonempty _)
  have offset (j : commonPlane P Q) : shifted B (j-w) = shifted (T+{b}) j := by
    rw [hb]
    unfold shifted
    rw [image_image]
    simp only [show ∀ x : commonPlane P Q, x-w-(j-w) = x-j by intro x; abel]
  apply trans
  refine run y.dir {b} B a (l-w) (d-w)
    (hv.trans eq) isCompact_singleton (convex_singleton _) (singleton_nonempty _) kb vb o two area ?_ ?_ ?_
  · intro x hx
    obtain ⟨j,hj⟩ := all x hx
    exact ⟨j-w,by rw [offset]; exact hj⟩
  · intro x hx e₀
    rw [offset]
    exact plus x hx e₀
  · intro x hx e₀
    rw [offset]
    exact minus x hx e₀
theorem LinesAtContacts.not_adjacent (lines : LinesAtContacts K P Q)
    (hK : Body K) (sum : K = P+Q) (kp : IsCompact P) (vp : Convex ℝ P)
    (dq : finrank ℝ (directions Q) = 4) (same : W = commonPlane P Q)
    (dim : finrank ℝ W = 2) (ret : ∀ z : W, σ z = z)
    {a b : BaseContact K} {U T : Set ↥W} (ma : ModelAt P Q a σ U) (mb : ModelAt Q P b σ T)
    {μ : ↥W ≃L[ℝ] Pair} (body : Body (U+T)) : ¬ AdjacentEdges μ U T := by
  subst W
  obtain ⟨p,hp,q,hq,eq,v,hv⟩ := ma.location
  have ker : LinearMap.ker (frameBase b.frame) = directions Q :=
    SetLike.ext fun z => mb.kernel z
  have force := lines a ma.kernel p hp q hq eq.symm (frameBase b.frame) σ ker ret
  exact not_adjacent_at mb hv (LineCancellations.no_crossing hK sum kp vp dq dim ker ret force) body

theorem NoTransverse.not_adjacent {hK : Body K} (lines : NoTransverse hK P Q)
    (sum : K = P+Q) (kp : IsCompact P) (vp : Convex ℝ P) (dq : finrank ℝ (directions Q) = 4)
    (same : W = commonPlane P Q) (ret : ∀ z : W, σ z = z)
    (pa : ∀ z, (e z).1 = 0 ↔ z ∈ directions P)
    (pb : ∀ z, (e' z).1 = 0 ↔ z ∈ directions Q)
    (ns : S.Nonempty) (ga : GenericCopies (e '' Q) R) (gb : GenericCopies (e' '' P) S)
    {μ : ↥W ≃L[ℝ] Pair} :
    let U := frameFibre e σ '' R
    let T := frameFibre e' σ '' S
    Body (U+T) → ¬ AdjacentEdges μ U T := by
  obtain ⟨y,model⟩ := model_at hK (sum.trans (add_comm _ _)) kp vp dq same ret pb ns gb
  subst W
  intro U T body edges
  obtain ⟨A,hA,copies⟩ := ga
  obtain ⟨r,test,hr⟩ := (dense_of_mem_residual
    ((lines e pa).and (eventually_mem_set.mpr hA))).nonempty
  obtain ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,face,run⟩ := test 1 one_ne_zero
  rw [sum] at hz
  obtain ⟨p,hp,q,hq,rfl⟩ := hz
  obtain ⟨v,hv⟩ := exposed_model sum (frame_body e hK) hp hq
    (show commonPlane P Q = commonPlane Q P from inf_comm _ _) ret pa face (copies r hr 1 one_ne_zero)
  have ky : LinearMap.ker (frameBase y.frame) = directions Q := SetLike.ext fun z => model.kernel z
  exact not_adjacent_at model hv (run p hp q hq rfl (frameBase y.frame) σ ky ret) body edges

end Matheron.Boundary
