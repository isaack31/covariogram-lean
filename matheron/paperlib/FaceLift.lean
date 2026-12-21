import FaceDominance
import SummandRank

/-! A longer side in the planar quotient lifts to a facet. After a
transverse tilt this facet outweighs the opposite face. -/
open Set MeasureTheory Filter
open scoped ENNReal Pointwise Topology
noncomputable section
namespace Matheron.Contact.Facet
local notation "Y" => EuclideanSpace ℝ (Fin 5)
open Module Matheron.Liu
open scoped RealInnerProductSpace
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "Frame" => (E ≃L[ℝ] (ℝ × Y))
local notation "Form" => (E →ₗ[ℝ] ℝ)
variable {l r : Form} {e : Frame} {K L P Q : Set E} {x y p u v : E}

variable {q : E}

/-- In planar coordinates (l,r) the top interval strictly contains the
bottom interval in the r coordinate. One may shear r by a multiple of
l to align the midpoints. The bottom interval may be a point. -/
structure Side (P : Set E) (l r : Form) (p x y : E) : Prop where
  low : p ∈ P
  left : x ∈ P
  right : y ∈ P
  width : l p < l x
  level : l y = l x
  range : ∀ t ∈ P, l t ∈ Icc (l p) (l x)
  gap : ∀ t ∈ P, l t = l p → r y < r t ∧ r t < r x

theorem Side.length (s : Side P l r p x y) : r x ≠ r y := by
  obtain ⟨a,b⟩ := s.gap p s.low rfl
  exact (a.trans b).ne'

theorem Side.reverse (s : Side P l r p x y) : Side P l (-r) p y x := by
  refine ⟨s.low,s.right,s.left,s.width.trans_eq s.level.symm,s.level.symm,?_,?_⟩
  · rw [s.level]
    exact s.range
  intro t ht h
  obtain ⟨a,b⟩ := s.gap _ ht h
  exact ⟨neg_lt_neg b,neg_lt_neg a⟩

theorem Side.coordinates (s : Side P l r p x y) :
    ∃ a b : E, l a = 1 ∧ r a = 0 ∧ l b = 0 ∧ r b = 1 := by
  let B := (r (x-y))⁻¹ • (x-y)
  let A := (l (x-p))⁻¹ • (x-p)
  have lB : l B = 0 := by simp [B,s.level]
  have rB : r B = 1 := by
    unfold B
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ (by rw [map_sub];exact sub_ne_zero.mpr s.length)]
  have lA : l A = 1 := by
    unfold A
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ (by rw [map_sub];exact (sub_pos.mpr s.width).ne')]
  exact ⟨A-r A • B,B,by simp [lA,lB],by simp [rB],lB,rB⟩

private theorem fixed (ker : ∀ z, l z = 0 ∧ r z = 0 ↔ z ∈ directions Q)
    {a b : E} (ha : a ∈ Q) (hb : b ∈ Q) : l a = l b ∧ r a = r b := by
  have eq := (ker (a-b)).mpr (Submodule.subset_span ⟨a,ha,b,hb,rfl⟩)
  simpa only [map_sub,sub_eq_zero] using eq

theorem Side.lift (s : Side P l r p x y) (sum : K = P+Q)
    (ker : ∀ z, l z = 0 ∧ r z = 0 ↔ z ∈ directions Q) (hq : q ∈ Q) :
    (∀ t ∈ K, l t ∈ Icc (l (p+q)) (l (x+q))) ∧
      ∀ t ∈ K, l t = l (p+q) → ∃ a ∈ P, l a = l p ∧ r t = r a + r q := by
  rw [sum]
  constructor
  · rintro _ ⟨a,ha,b,hb,rfl⟩
    rw [map_add,map_add,map_add,(fixed ker hb hq).1]
    exact ⟨add_le_add_left (s.range a ha).1 _,add_le_add_left (s.range a ha).2 _⟩
  rintro _ ⟨a,ha,b,hb,rfl⟩ h
  rw [map_add,map_add,(fixed ker hb hq).1] at h
  exact ⟨a,ha,add_right_cancel h,by rw [map_add,(fixed ker hb hq).2]⟩

private theorem compact_at (k : IsCompact K) (e : Frame) (t : ℝ) :
    IsCompact {w | (t,w) ∈ e '' K} := by
  have h := k.image e.continuous
  apply (h.image continuous_snd).of_isClosed_subset
  · exact h.isClosed.preimage (continuous_const.prodMk continuous_id)
  exact fun w hw => ⟨(t,w),hw,rfl⟩

theorem Side.thick (s : Side P l r p x y) (hK : Body K) (sum : K = P+Q)
    (ker : ∀ z, l z = 0 ∧ r z = 0 ↔ z ∈ directions Q)
    (hq : q ∈ Q) (fst : ∀ a, (e a).1 = l a) :
    Body {w | (l (x+q),w) ∈ e '' K} := by
  let H := l (x+q)
  let F : Set Y := {w | (H,w) ∈ e '' K}
  let f := (LinearMap.snd ℝ ℝ Y).comp e.toLinearEquiv.toLinearMap
  have inside (a : E) (ha : a ∈ P) (la : l a = l x) (t : E) (ht : t ∈ Q) :
      f (a+t) ∈ F := by
    refine ⟨a+t,by rw [sum]; exact ⟨a,ha,t,ht,rfl⟩,Prod.ext ?_ rfl⟩
    change (e (a+t)).1 = l (x+q)
    rw [fst,map_add,map_add,la,(fixed ker ht hq).1]
  have sp : directions Q ≤ (vectorSpan ℝ F).comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,b,hb,rfl⟩
    change f (a-b) ∈ vectorSpan ℝ F
    rw [show a-b = (x+a)-(x+b) by abel,map_sub]
    exact vsub_mem_vectorSpan ℝ (inside x s.left rfl a ha) (inside x s.left rfl b hb)
  have tangent : f (x-y) ∈ vectorSpan ℝ F := by
    rw [show x-y = (x+q)-(y+q) by abel,map_sub]
    exact vsub_mem_vectorSpan ℝ (inside x s.left rfl q hq) (inside y s.right s.level q hq)
  have cv : Convex ℝ F := by
    intro a ha b hb i j hi hj ij
    have h := (hK.convex.linear_image e.toLinearEquiv.toLinearMap)
      (show (H,a) ∈ e '' K from ha) (show (H,b) ∈ e '' K from hb) hi hj ij
    change (i • H + j • H,i • a+j • b) ∈ e '' K at h
    rw [← add_smul,ij,one_smul] at h
    exact h
  refine ⟨cv,compact_at hK.compact e H,?_⟩
  have hn : (affineSpan ℝ F : Set Y).Nonempty :=
    ⟨_,subset_affineSpan ℝ F (inside x s.left rfl q hq)⟩
  change (interior F).Nonempty
  rw [cv.interior_nonempty_iff_affineSpan_eq_top,
    ← AffineSubspace.direction_eq_top_iff_of_nonempty hn,direction_affineSpan]
  apply top_unique
  intro w _
  let a := e.symm (0,w)
  let c := r a / r (x-y)
  have la : l a = 0 := by rw [← fst]; unfold a; rw [e.apply_symm_apply]
  have nz : r (x-y) ≠ 0 := by rw [map_sub]; exact sub_ne_zero.mpr s.length
  have mem : a - c • (x-y) ∈ directions Q := by
    apply (ker _).mp
    constructor
    · rw [map_sub,la,map_smul,map_sub,s.level,sub_self,smul_zero,sub_zero]
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ nz,sub_self]
  have m : f (a - c • (x-y)) ∈ vectorSpan ℝ F := sp mem
  rw [map_sub,map_smul] at m
  have g := (vectorSpan ℝ F).add_mem m ((vectorSpan ℝ F).smul_mem c tangent)
  rw [sub_add_cancel] at g
  change (e (e.symm (0,w))).2 ∈ vectorSpan ℝ F at g
  rwa [e.apply_symm_apply] at g

theorem Side.excludes (s : Side P l r p x y) (hK : Body K) (sum : K = P+Q)
    (ker : ∀ z, l z = 0 ∧ r z = 0 ↔ z ∈ directions Q)
    (hu : ∀ t, ⟪u,t⟫ = l t) (hv : ∀ t, ⟪v,t⟫ = r t) :
    ∀ᶠ t : ℝ in atTop, ∀ z : ℕ → ℂ, (∀ j, 0 ≤ (z j).re) →
      Tendsto (fun j => ‖z j‖) atTop atTop →
      (∀ j, exponentialTransform K (Liu.axis (t • v) + z j • Liu.axis u) = 0) → False := by
  obtain ⟨a,ha⟩ := hK.full.mono interior_subset
  rw [sum] at ha
  obtain ⟨_,_,q,hq,_⟩ := ha
  obtain ⟨b,_,lb,rb,_⟩ := s.coordinates
  obtain ⟨e,g,fst,snd⟩ := adapted l r lb rb
  obtain ⟨bound,low⟩ := s.lift sum ker hq
  have mem (a : E) (ha : a ∈ P) : a+q ∈ K := by
    rw [sum]
    exact ⟨a,ha,q,hq,rfl⟩
  have sec (a : E) (ha : a ∈ P) : (l (a+q),(e (a+q)).2) ∈ e '' K :=
    ⟨a+q,mem a ha,Prod.ext (fst _) rfl⟩
  have gt : ∀ w ∈ {w | (l (p+q),w) ∈ e '' K}, g w < g (e (x+q)).2 := by
    rintro w ⟨t,ht,eq⟩
    have le : l t = l (p+q) := (fst t).symm.trans (congrArg Prod.fst eq)
    obtain ⟨a,ha,ea,et⟩ := low t ht le
    rw [← show (e t).2 = w from congrArg Prod.snd eq,snd,snd,et,map_add]
    exact add_lt_add_left (s.gap a ha ea).2 _
  have ge := dominates (s.thick hK sum ker hq fst) (compact_at hK.compact e (l (p+q)))
    ⟨_,sec p s.low⟩ (sec x s.left) g gt
  filter_upwards [ge] with t large
  intro z hz freq zeros
  exact no_high_zeros hK e (fun t => (fst t).trans (hu t).symm) g
    (fun t => (snd t).trans (hv t).symm) t ⟨p+q,mem p s.low,fst _⟩
    ⟨x+q,mem x s.left,fst _⟩ (fun t ht => by rw [fst]; exact bound _ ht) large hz freq zeros

end Matheron.Contact.Facet
