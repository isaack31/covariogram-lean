import CentralFibres
import FrameCopies

/-! A least section need only be attained at one prescribed pair of
opposite supports. It can sit at a slope missed by every generic test.
The other sections need only contain translates of this section. -/
open Set MeasureTheory Module Filter Matheron.Contact Matheron.Liu
open scoped Pointwise RealInnerProductSpace Topology
noncomputable section
namespace Matheron.Liu
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
variable {J B : Set (X × Y)} {R : Set Y} {u : X}

/-- The first field is equivalent for compact convex J and nonempty R to
containment up to translation in every fibre. The second requires just
one pair of strictly exposed points of the base. -/
structure PairedMinimum (J : Set (X × Y)) (R : Set Y) : Prop where
  hits : TemplateHits J R
  ends : ∃ u, StrictCopy J R u ∧ StrictCopy J R (-u)

theorem GenericCopies.paired (h : GenericCopies J R) (k : IsCompact J) :
    PairedMinimum J R := by
  refine ⟨(h.contacts k).1,?_⟩
  obtain ⟨S,hs,copies⟩ := h
  obtain ⟨r,hr⟩ := (dense_of_mem_residual hs).nonempty
  refine ⟨unit2 0 + r • unit2 1,?_,?_⟩
  · simpa only [one_smul] using copies r hr 1 one_ne_zero
  · simpa only [neg_smul,one_smul] using copies r hr (-1) (by norm_num)

theorem PairedMinimum.data (h : PairedMinimum J R) (k : IsCompact J) :
    IsCompact R ∧ R.Nonempty := by
  obtain ⟨_,⟨_,s,⟨p,hp,rfl⟩,_,eq⟩,_⟩ := h.ends
  have back : (fun y => y+s) '' sec4 J p.1 = R := by
    rw [eq,image_image]
    simp
  have ne : (sec4 J p.1).Nonempty := ⟨p.2,hp⟩
  rw [← back]
  exact ⟨(sec4_compact k _).image (continuous_id.add continuous_const),ne.image _⟩

theorem PairedMinimum.shift (h : PairedMinimum J R) (u : Y) :
    PairedMinimum J ({u}+R) := by
  have move (s : Y) : (fun t => t-(u+s)) '' ({u}+R) = (fun t => t-s) '' R := by
    rw [singleton_add,image_image]
    simp only [show ∀ z : Y, u+z-(u+s) = z-s by intro z; abel]
  have copy (m : X) (c : StrictCopy J R m) : StrictCopy J ({u}+R) m := by
    obtain ⟨x,s,hx,face,eq⟩ := c
    exact ⟨x,u+s,hx,face,eq.trans (move s).symm⟩
  obtain ⟨m,a,b⟩ := h.ends
  refine ⟨h.hits.mono ?_,m,copy _ a,copy _ b⟩
  rintro _ ⟨x,face,s,sub⟩
  exact ⟨x,face,u+s,by rwa [move]⟩

theorem TemplateHits.vertical (h : TemplateHits J R)
    {c : X} (vert : ∀ p ∈ B, p.1 = c) : TemplateHits (J+B) (R + Prod.snd '' B) := by
  apply h.mono
  rintro m ⟨x,face,s,sub⟩
  refine ⟨x+c,?_,s,?_⟩
  · rintro _ ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
    rw [Prod.fst_add,vert _ hb,inner_add_right,inner_add_right,add_le_add_iff_right]
    exact face _ ⟨a,ha,rfl⟩
  · rw [sec4_vertical vert]
    rintro _ ⟨_,⟨t,ht,v,hv,rfl⟩,rfl⟩
    exact ⟨t-s,sub ⟨t,ht,rfl⟩,v,hv,show t-s+v = t+v-s by abel⟩

end Matheron.Liu

namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
variable {J : Set (X × Y)} {R : Set Y}

/-- Reflect an inscribed translate at a generic central section, then
propagate the reflected inclusion to all fibres by compact convexity. -/
theorem GenericCentres.reflected (gc : GenericCentres J) (hit : TemplateHits J R)
    (k : IsCompact J) (v : Convex ℝ J) (nr : R.Nonempty) : TemplateHits J (-R) := by
  obtain ⟨S,hS,g⟩ := Filter.eventually_iff_exists_mem.mp gc
  apply dense_normals (dense_of_mem_residual hS)
  intro r hr b nb
  obtain ⟨x,⟨hx,face⟩,c,hc⟩ := g r hr b nb
  obtain ⟨s,sub⟩ := hit.everywhere k v nr x hx
  refine ⟨x,?_, -(c+s), ?_⟩
  · intro y hy
    by_contra! less
    exact less.ne (congrArg (fun z => ⟪b • (unit2 0 + r • unit2 1),z⟫)
      (face y hy less.le)).symm
  · rintro _ ⟨z,hz,rfl⟩
    change z - -(c+s) ∈ sec4 J x
    rw [show z - -(c+s) = c - (-z-s) by abel]
    exact (hc _).mp (sub ⟨-z,hz,rfl⟩)

/-- One attained minimum, even at an interior base point, is central.
There is no exposed-point assumption in this step. -/
theorem GenericCentres.minimum (gc : GenericCentres J) (hit : TemplateHits J R)
    (k : IsCompact J) (v : Convex ℝ J)
    {x : X} {d : Y} (hx : x ∈ Prod.fst '' J) (eq : sec4 J x = (fun t => t-d) '' R) :
    HasCentre R := by
  have nr : R.Nonempty := by
    obtain ⟨p,hp,h⟩ := hx
    have mem : p.2 ∈ sec4 J x := by rw [← h]; exact hp
    rw [eq] at mem
    obtain ⟨t,ht,_⟩ := mem
    exact ⟨t,ht⟩
  obtain ⟨b,sub⟩ := (gc.reflected hit k v nr).everywhere k v nr.neg x hx
  rw [eq] at sub
  apply Fibre.centre_of_closed (d-b)
  intro z hz
  obtain ⟨t,ht,he⟩ := sub ⟨-z,by simpa using hz,rfl⟩
  change t-d = -z-b at he
  rw [show d-b-z = t by rw [sub_eq_iff_eq_add.mp he]; abel]
  exact ht

end Matheron.Boundary
