import RecurringScales
import LocalScales

/-! Scale comparisons at generic exposed sections. A countable
choice on a nonmeagre set of slopes provides a recurring size. -/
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

theorem scale_location {r : ℝ} {i : V} (h : ScaleContact K P Q T r i) :
    ∃ c : BaseContact K, LocatedAt P Q c (((1-r)/r) • T) := by
  obtain ⟨c,x,y,hx,hy,_,proj,loc,w,eq⟩ := h
  refine ⟨c,proj,x,hx,y,hy,loc,-w,?_⟩
  rw [eq,shifted,singleton_add]
  exact image_congr (fun z _ => by rw [sub_neg_eq_add,add_comm])

theorem scale_contacts (hK : Body K) (sum : K = P+Q)
    (proj : ∀ z, (e z).1 = 0 ↔ z ∈ directions P) :
    ∀ᶠ z in residual ℝ, ∀ b : ℝ, b ≠ 0 →
      let u := b • (unit2 0 + z • unit2 1)
      ∀ r : ℝ, StrictCopy (e '' Q) (scaleModel e T r) u →
        ScaleContact K P Q T r (baseAxis e u) := by
  let W := commonPlane P Q
  obtain ⟨U,hU⟩ := W.exists_isCompl
  let σ := W.projectionOnto U hU
  have ret : ∀ w : W, σ w = w := fun w => by
    unfold σ
    rw [Submodule.projectionOnto_apply_left]
  have cv : Convex ℝ (e '' K) := hK.convex.linear_image e.toLinearEquiv.toLinearMap
  filter_upwards [generic_section_mean (hK.compact.image e.continuous) cv (frame_body e hK)]
    with z hz b nb v r copy
  obtain ⟨_,⟨_,⟨t,ht,rfl⟩,rfl⟩,face,avg⟩ := hz b nb
  rw [sum] at ht
  obtain ⟨x,hx,y,hy,rfl⟩ := ht
  have pos := sum_fibre_pos hK sum proj hx hy rfl
  obtain ⟨d,hd⟩ := exposed_model sum (frame_body e hK) hx hy
    (show W = commonPlane Q P from inf_comm _ _) ret proj face copy
  rw [scaleModel,retract_inFibre ret (fun w => (proj w).mpr w.property.1)] at hd
  refine ⟨⟨e,v,_,frame_body e hK,face,pos,avg⟩,x,y,hx,hy,rfl,proj,rfl,-d,?_⟩
  rw [hd,shifted,singleton_add]
  exact image_congr (fun a _ => by rw [sub_eq_add_neg,add_comm])

private theorem end_contacts (hK : Body K) (sum : K = P+Q)
    (proj : ∀ z, (e z).1 = 0 ↔ z ∈ directions P) :
    ∀ᶠ z in residual ℝ,
      let v := unit2 0 + z • unit2 1
      (∀ r, HasScale Q e T v r → ScaleContact K P Q T r (baseAxis e v)) ∧
      (∀ r, HasScale Q e T (-v) r → ScaleContact K P Q T r (-baseAxis e v)) := by
  filter_upwards [scale_contacts (T := T) hK sum proj] with z hz v
  have first := hz 1 one_ne_zero
  have last := hz (-1) (by norm_num)
  simp only [one_smul] at first
  simp only [neg_one_smul] at last
  have neg : baseAxis e (-v) = -baseAxis e v := by
    ext1 a
    change (⟪-v,(e a).1⟫:ℂ) = -(⟪v,(e a).1⟫:ℂ)
    rw [inner_neg_left,Complex.ofReal_neg]
  rw [← neg]
  exact ⟨fun r h => first r h.2,fun r h => last r h.2⟩

theorem HomotheticEnds.contact (sh : HomotheticEnds Q e T)
    (hK : Body K) (sum : K = P+Q) (proj : ∀ z, (e z).1 = 0 ↔ z ∈ directions P) :
    ∃ r ∈ Ioc (0:ℝ) 1, ∃ i, ScaleContact K P Q T r i := by
  obtain ⟨z,⟨⟨r,s⟩,_⟩,h,_⟩ :=
    (dense_of_mem_residual (inter_mem sh (end_contacts (T := T) hK sum proj))).nonempty
  exact ⟨r,s.1,_,h r s⟩

private theorem repeats {D : Set ℝ} (few : D.Countable)
    (sizes : ∃ᶠ z in residual ℝ, ∃ r ∈ D, r ∈ Ioc (0:ℝ) 1 ∧
      ScaleContact K P Q T r (baseAxis e (unit2 0 + z • unit2 1))) :
    ∃ r ∈ Ioc (0:ℝ) 1, {z : ℝ | ScaleContact K P Q T r
      (baseAxis e (unit2 0 + z • unit2 1))}.Infinite := by
  let S (r : ℝ) := {z : ℝ | ScaleContact K P Q T r (baseAxis e (unit2 0 + z • unit2 1))}
  by_contra no
  have small (r : ℝ) (hr : r ∈ D ∩ Ioc (0:ℝ) 1) : (S r).Finite :=
    Set.not_infinite.mp fun inf => no ⟨r,hr.2,inf⟩
  have off : (⋂ r ∈ D ∩ Ioc (0:ℝ) 1, (S r)ᶜ) ∈ residual ℝ :=
    (countable_bInter_mem (few.mono inter_subset_left)).mpr fun r hr =>
      residual_of_dense_open (small r hr).isClosed.isOpen_compl
        ((small r hr).countable.dense_compl (𝕜 := ℝ))
  obtain ⟨z,⟨r,dr,hr,c⟩,out⟩ := (sizes.and_eventually off).exists
  exact mem_iInter₂.mp out r ⟨dr,hr⟩ c

/-- Repetition removes the exceptional sizes in the first orientation
apart from finitely many slopes. Opposite contacts determine the size
in the second orientation without any countability there. -/
theorem generic_of_countable_scales (hK : Body K) (hL : Body L) (fact : Factorization K L f g)
    (sum : K = P+Q) (kp : IsCompact P) (vp : Convex ℝ P) (kq : IsCompact Q)
    (dq : finrank ℝ (directions Q) = 4) (dim : finrank ℝ (commonPlane P Q) = 2)
    (ef : UniformExpansion (recentered f p) {i | ∀ z ∈ directions Q, i z = 0})
    (eg : UniformExpansion (recentered g q) {i | ∀ z ∈ directions P, i z = 0})
    {e' : Frame} (m : FaceMinimum P Q e' T u) (fail : ¬ Splits (K-K))
    (proj : ∀ z, (e z).1 = 0 ↔ z ∈ directions P) (sizes : CountableScales Q e T)
    (S : SlopeChart {i | ∀ z ∈ directions P, i z = 0})
    (chart : ∀ z : ℝ, S.dir z = baseAxis e (unit2 0 + z • unit2 1)) :
    ∃ r ∈ Ioc (0:ℝ) 1, GenericCopies (e '' Q) (scaleModel e T r) := by
  have equal {r t : ℝ} {i : V} (hr : r ∈ Ioc (0:ℝ) 1) (ht : t ∈ Ioc (0:ℝ) 1)
      (first : ScaleContact K P Q T r i) (last : ScaleContact K P Q T t (-i)) : t = r := by
    by_contra ne
    apply fail
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact split_of_opposite_scales hK hL fact sum kp vp kq dq dim ef eg m
        ht.1 lt hr.2 first last
    exact split_of_opposite_scales hK hL fact sum kp vp kq dq dim ef eg m
      hr.1 gt ht.2 last (by rwa [neg_neg])
  have good := sizes.shapes.and (end_contacts (T := T) hK sum proj)
  obtain ⟨D,count,often⟩ := sizes.few
  have freq : ∃ᶠ z in residual ℝ, ∃ r ∈ D, r ∈ Ioc (0:ℝ) 1 ∧
      ScaleContact K P Q T r (baseAxis e (unit2 0 + z • unit2 1)) := by
    refine (often.and_eventually good).mono ?_
    rintro z ⟨⟨r,dr,alt⟩,⟨⟨t,pt⟩,_⟩,plus,minus⟩
    refine ⟨r,dr,?_⟩
    rcases alt with hv|hv
    · exact ⟨hv.1,plus _ hv⟩
    rw [equal pt.1 hv.1 (plus _ pt) (minus _ hv)]
    exact ⟨pt.1,plus _ pt⟩
  obtain ⟨s,hs,inf⟩ := repeats count freq
  simp_rw [← chart] at inf
  have fin := finite_exceptional_scales hK hL fact sum kp vp kq dq dim ef eg m fail
    hs.1 hs.2 S inf
  have off := residual_of_dense_open fin.isClosed.isOpen_compl
    (fin.countable.dense_compl (𝕜 := ℝ))
  refine ⟨s,hs,_,inter_mem good off,?_⟩
  rintro z ⟨⟨⟨⟨r,pr⟩,⟨t,pt⟩⟩,plus,minus⟩,away⟩
  have first := plus _ pr
  have ts := equal pr.1 pt.1 first (minus _ pt)
  have rs : r = s := by
    by_contra ne
    rw [← chart] at first
    exact away ⟨r,pr.1,ne,first⟩
  subst t
  subst r
  exact strict_rescale pr.2 pt.2

end Matheron.Boundary
