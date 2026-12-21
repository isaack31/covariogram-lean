import GenericScales
import SelectedShapes

/-! A paired minimum on one base and countably many homothetic
scales in one orientation on the other suffice for the product
conclusion. The two sets of supporting directions are independent. -/
open Set MeasureTheory Module Filter Matheron.Liu Matheron.Contact
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
local notation "X₄" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (E ≃L[ℝ] (X₂ × X₄))
variable {K L P Q : Set E} {f g : V → ℂ} {p q x y : E}
    {a : BaseContact K} {e : Frame} {u : X₂} {T : Set ↥(commonPlane P Q)}


private theorem pull_copy {W : Submodule ℝ E} (U S : Set W) (w d : W)
    (sub : shifted U d ⊆ w +ᵥ S) :
    {-(d+w)} + U ⊆ S ∧ (w +ᵥ S = shifted U d → S = {-(d+w)} + U) := by
  have inc : {-(d+w)} + U ⊆ S := by
    rw [singleton_add]
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨v,hv,eq⟩ := sub ⟨t,ht,rfl⟩
    change w+v = t-d at eq
    change -(d+w)+t ∈ S
    rw [show -(d+w)+t = v by rw [← sub_add_cancel t d,← eq]; abel]
    exact hv
  refine ⟨inc,fun eq => Subset.antisymm ?_ inc⟩
  intro v hv
  have mem : w+v ∈ shifted U d := by rw [← eq]; exact ⟨v,hv,rfl⟩
  obtain ⟨t,ht,et⟩ := mem
  change t-d = w+v at et
  refine ⟨_,rfl,t,ht,?_⟩
  rw [← sub_add_cancel t d,et]
  abel

private theorem face_of_model {σ : E →ₗ[ℝ] ↥(commonPlane P Q)}
    (ret : ∀ w : commonPlane P Q, σ w = w)
    (model : ModelAt Q P a σ T) (body : Body T) :
    FaceMinimum P Q a.frame T a.dir := by
  let Z : Set ↥(commonPlane P Q) := 0
  have nz : Z.Nonempty := singleton_nonempty 0
  obtain ⟨fit,d,_,top,_⟩ := model.faces Z nz
  have ker : LinearMap.ker (frameBase a.frame) = directions Q :=
    SetLike.ext fun z => model.kernel z
  have base := thick_base (P := P) (p := frameBase a.frame) (q := σ) nz
  refine ⟨model.kernel,body,?_,?_⟩
  · intro v hv
    obtain ⟨s,sub⟩ := fit _ (base.symm ▸ mem_image_of_mem (frameBase a.frame) hv)
    rw [thick_slice ker ret v hv,show Z = 0 from rfl,add_zero,add_zero] at sub
    exact ⟨_,(pull_copy _ _ _ _ sub).1⟩
  intro v hv sup
  have eq := top _ (base.symm ▸ mem_image_of_mem (frameBase a.frame) hv)
    (by rw [base]; exact sup)
  rw [thick_slice ker ret v hv,show Z = 0 from rfl,add_zero,add_zero] at eq
  exact ⟨_,(pull_copy _ _ _ _ eq.ge).2 eq⟩

private theorem model_body (areas : ContactAreas K Q P)
    (kp : IsCompact P) (vp : Convex ℝ P) (kq : IsCompact Q) (vq : Convex ℝ Q)
    (dim : finrank ℝ (commonPlane P Q) = 2)
    (ma : LocatedAt Q P a T) {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) {i : V}
    (sc : ScaleContact K P Q T r i) : Body T := by
  obtain ⟨b,mb⟩ := scale_location sc
  have both := areas.full_models (inf_comm _ _) kq vq kp vp ma mb
  obtain ⟨_,_,p,_,_,s,eq⟩ := ma.location
  have move : {s}+sectionAt P (commonPlane P Q) p = T := by
    rw [eq,shifted,singleton_add,image_image]
    simp
  have cv : Convex ℝ T := move ▸ (convex_singleton s).add (section_convex vp _ p)
  have kt : IsCompact T := move ▸ isCompact_singleton.add (section_compact kp _ p)
  have pos := mul_pos (sq_pos_of_pos hr.1) (vol_pos both)
  have scale := Mean.scale_translate dim cv 0 hr.1 hr.2
  rw [show ({0} : Set ↥(commonPlane P Q)) = 0 from rfl,zero_add] at scale
  exact ⟨cv,kt,full_of_positive cv (pos.trans_eq scale)⟩

variable {α β : C(E,ℝ)} {k : ℕ → ℕ} {e' : Frame}

/-- Use a minimum on the fixed side and countably many scales on the
other to produce the missing minimum. The order of the two factors
is explicit so the same proof applies to the reflected partner. -/
theorem paired_of_countable_scales (hK : Body K) (hL : Body L) (fact : Factorization K L f g)
    (sum : K = Q+P) (kp : IsCompact P) (vp : Convex ℝ P) (kq : IsCompact Q) (vq : Convex ℝ Q)
    (da : finrank ℝ (directions Q) = 4) (dw : finrank ℝ (commonPlane P Q) = 2)
    (ef : UniformExpansion (recentered f p) {i | ∀ z ∈ directions Q, i z = 0})
    (eg : UniformExpansion (recentered g q) {i | ∀ z ∈ directions P, i z = 0})
    (areas : ContactAreas K Q P) (fail : ¬ Splits (K-K))
    (pa : ∀ z, (e z).1 = 0 ↔ z ∈ directions Q)
    (pb : ∀ z, (e' z).1 = 0 ↔ z ∈ directions P)
    (minima : PairedMinimum (e '' P) (inFibre e T))
    (sizes : CountableScales Q e' T) : ∃ U, PairedMinimum (e' '' Q) U := by
  let W := commonPlane P Q
  obtain ⟨N,hN⟩ := W.exists_isCompl
  let σ := W.projectionOnto N hN
  have ret : ∀ z : W, σ z = z := fun z => by
    unfold σ
    rw [Submodule.projectionOnto_apply_left]
  obtain ⟨_,nr⟩ := minima.data (kp.image e.continuous)
  obtain ⟨c,mc⟩ := model_at_minimum hK sum kp vp da rfl ret pa nr minima
  rw [retract_inFibre ret (fun w => (pa w).mpr w.property.2)] at mc
  obtain ⟨r,hr,_,sc⟩ := sizes.shapes.contact hK (sum.trans (add_comm _ _)) pb
  have body := model_body areas kp vp kq vq dw
    mc.toLocatedAt hr sc
  obtain ⟨S,chart⟩ := frame_chart e' pb
  obtain ⟨s,_,copies⟩ := generic_of_countable_scales hK hL fact (sum.trans (add_comm _ _)) kp vp kq da dw
    ef eg (face_of_model ret mc body) fail pb sizes S chart
  exact ⟨_,copies.paired (kq.image e'.continuous)⟩

/-- Only the first frame requires a minimum at both ends. In the
second frame the generic sections may have different sizes even
at opposite supports. Only one end, chosen separately on each slope
of a nonmeagre set, needs a countable set of admissible sizes. -/
theorem sixProducts_of_countable_scales (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L)
    (sel : Surface.SelectedRates hK hL α β) (fact : Factorization K L f g)
    (hk : StrictMono k) (af : AxisGrowth f k α) (ag : AxisGrowth g k β)
    (ef : UniformExpansion (recentered f p) (horizontal α))
    (eg : UniformExpansion (recentered g q) (horizontal β))
    (pa : ∀ z, (e z).1 = 0 ↔ z ∈ directions (summand α))
    (pb : ∀ z, (e' z).1 = 0 ↔ z ∈ directions (summand β))
    {U : Set ↥(commonPlane (summand β) (summand α))}
    (minima : PairedMinimum (e '' summand β) (inFibre e U))
    (sizes : CountableScales (summand α) e' U) :
    SixProducts K L := by
  by_contra fail
  have notPair := mt productPair_iff_sixProducts.mp fail
  have rem := (sel.plane eq bad notPair).remaining hK hL eq bad notPair
  obtain ⟨split,da,_,dim,_⟩ := rem.prior.plane
  obtain ⟨_,copies⟩ := paired_of_countable_scales hK hL fact split.sum
    split.right.1 split.right.2.1 split.left.1 split.left.2.1 da
    (by rw [commonPlane,inf_comm]; exact dim) ef eg
    (areas_of_expansions hK hL rem fact ef eg) rem.prior.common pa pb minima sizes
  exact fail (sixProducts_of_paired_minima hK hL eq bad sel fact hk af ag ef eg pa pb minima copies)

end Matheron.Boundary
