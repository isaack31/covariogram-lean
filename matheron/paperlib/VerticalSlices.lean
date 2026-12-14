import IntervalExtrusion

open Set Metric
open scoped Pointwise
noncomputable section
namespace Matheron.Fibre

variable {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {A : Set (X × ℝ)} {B : Set (Y × ℝ)}

/-- Vertical sections can be empty, including outside the projection. -/
def slice (A : Set (X × ℝ)) (x : X) : Set ℝ := {z | (x,z) ∈ A}

def grow (A : Set (X × ℝ)) : Set (X × ℝ) :=
  {p | p.2 ∈ slice A p.1 + unitSegment}

/-- Sum in the vertical coordinate only. -/
def fuse (A : Set (X × ℝ)) (B : Set (Y × ℝ)) : Set ((X × Y) × ℝ) :=
  {p | p.2 ∈ slice A p.1.1 + slice B p.1.2}

theorem slice_compact (ha : IsCompact A) (x : X) : IsCompact (slice A x) := by
  apply (ha.image continuous_snd).of_isClosed_subset
  · exact ha.isClosed.preimage (continuous_const.prodMk continuous_id)
  · exact fun z hz => ⟨(x,z),hz,rfl⟩

theorem slice_convex [NormedSpace ℝ X] (ha : Convex ℝ A) (x : X) : Convex ℝ (slice A x) := by
  intro z hz w hw a b a0 b0 ab
  have t := ha (show (x,z) ∈ A from hz) (show (x,w) ∈ A from hw) a0 b0 ab
  change (a • x + b • x,a • z + b • w) ∈ A at t
  rw [← add_smul,ab,one_smul] at t
  exact t

theorem grow_compact (ha : IsCompact A) : IsCompact (grow A) := by
  let f (z : (X × ℝ) × ℝ) := (z.1.1,z.1.2+z.2)
  have e : grow A = f '' (A ×ˢ unitSegment) := by
    ext ⟨x,u⟩
    constructor
    · rintro ⟨z,hz,w,hw,e⟩
      change z+w = u at e
      exact ⟨((x,z),w),⟨hz,hw⟩,Prod.ext rfl e⟩
    · rintro ⟨⟨⟨a,z⟩,w⟩,⟨hz,hw⟩,h⟩
      change (a,z+w) = (x,u) at h
      cases h
      exact ⟨z,hz,w,hw,rfl⟩
  rw [e]
  exact (ha.prod isCompact_Icc).image (show Continuous f by unfold f; fun_prop)

theorem fuse_compact (ha : IsCompact A) (hb : IsCompact B) : IsCompact (fuse A B) := by
  let f (z : (X × ℝ) × (Y × ℝ)) := ((z.1.1,z.2.1),z.1.2+z.2.2)
  have e : fuse A B = f '' (A ×ˢ B) := by
    ext ⟨⟨x,y⟩,u⟩
    constructor
    · rintro ⟨z,hz,w,hw,e⟩
      change z+w = u at e
      exact ⟨((x,z),(y,w)),⟨hz,hw⟩,Prod.ext rfl e⟩
    · rintro ⟨⟨⟨a,z⟩,⟨b,w⟩⟩,⟨hz,hw⟩,h⟩
      change ((a,b),z+w) = ((x,y),u) at h
      cases h
      exact ⟨z,hz,w,hw,rfl⟩
  rw [e]
  exact (ha.prod hb).image (show Continuous f by unfold f; fun_prop)

theorem grow_neg (A : Set (X × ℝ)) : grow (-A) = -grow A := by
  ext ⟨x,z⟩
  change z ∈ slice (-A) x + unitSegment ↔ -z ∈ slice A (-x) + unitSegment
  constructor
  · rintro ⟨u,hu,v,hv,e⟩
    change u+v = z at e
    rw [← e]
    exact ⟨-u,hu,-v,by change -1 ≤ -v ∧ -v ≤ 1; obtain ⟨l,r⟩ := hv; constructor <;> linarith,by simp [add_comm]⟩
  · rintro ⟨u,hu,v,hv,e⟩
    change u+v = -z at e
    refine ⟨-u,?_, -v,?_,?_⟩
    · change -(x,-u) ∈ A
      simpa using (show (-x,u) ∈ A from hu)
    · change -1 ≤ -v ∧ -v ≤ 1; obtain ⟨l,r⟩ := hv; constructor <;> linarith
    · change -u + -v = z
      rw [← neg_add,e,neg_neg]

end Matheron.Fibre
