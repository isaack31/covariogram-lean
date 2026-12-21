import SectionTrace
import Laplace

/-! Localize the excess of a section at a translated copy. Work with
all admissible translations at once, including nonunique choices. -/
open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Liu
local notation "X" => EuclideanSpace ℝ (Fin 2)

/-- All translations of a fixed template contained in the sections.
The sign convention is that adding the shift to a section makes it contain T. -/
def copyGraph {Z : Type} [Sub Z] (J : Set (X × Z)) (T : Set Z) :=
  {p : X × Z | ∀ t ∈ T, (p.1,t-p.2) ∈ J}

theorem copyGraph_compact {Z : Type} [NormedAddCommGroup Z]
    {J : Set (X × Z)} {T : Set Z} (k : IsCompact J) (ne : T.Nonempty) :
    IsCompact (copyGraph J T) := by
  let G := copyGraph J T
  obtain ⟨w,hw⟩ := ne
  have cl : IsClosed G := by
    rw [show G = ⋂ t ∈ T, {p : X × Z | (p.1,t-p.2) ∈ J} by ext p; simp [G,copyGraph]]
    exact isClosed_iInter fun t => isClosed_iInter fun _ =>
      k.isClosed.preimage (continuous_fst.prodMk (continuous_const.sub continuous_snd))
  have h := k.image (show Continuous (fun p : X × Z => (p.1,w-p.2)) by fun_prop)
  refine h.of_isClosed_subset cl ?_
  intro p hp
  exact ⟨(p.1,w-p.2),hp w hw,by simp⟩

end Matheron.Liu

namespace Matheron.Boundary
open Matheron.Liu
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {Y : Type} [NormedAddCommGroup Y]
variable {J : Set (X × Y)} {T : Set Y} {u : X} {s : Y}

abbrev sliceAt (J : Set (X × Y)) (x : X) := Matheron.Contact.sec4 J x

theorem sliceAt_compact (k : IsCompact J) (x : X) : IsCompact (sliceAt J x) :=
  Matheron.Contact.sec4_compact k x

def shifted (T : Set Y) (s : Y) := (fun z => z-s) '' T

theorem shifted_compact (kt : IsCompact T) (s : Y) : IsCompact (shifted T s) :=
  kt.image (continuous_id.sub continuous_const)

def fits (J : Set (X × Y)) (T : Set Y) :=
  ∀ x ∈ Prod.fst '' J, ∃ r : Y, shifted T r ⊆ sliceAt J x

def tightFace (J : Set (X × Y)) (T : Set Y) (u : X) (s : Y) :=
  ∀ x ∈ Prod.fst '' J, ⟪u,x⟫ = supportValue (Prod.fst '' J) 0 u → sliceAt J x = shifted T s

variable [InnerProductSpace ℝ Y]

theorem shift_unique (k : IsCompact T) (ne : T.Nonempty) {r : Y}
    (sub : shifted T r ⊆ shifted T s) : r = s := by
  obtain ⟨z,hz,maxi⟩ := k.exists_isMaxOn ne (innerSL ℝ (s-r)).continuous.continuousOn
  obtain ⟨w,hw,eq⟩ := sub ⟨z,hz,rfl⟩
  have e : w = z + (s-r) := by
    change w-s = z-r at eq
    rw [sub_eq_iff_eq_add.mp eq]
    abel
  have le : ⟪s-r,w⟫ ≤ ⟪s-r,z⟫ := maxi hw
  rw [e,inner_add_right] at le
  by_contra h
  exact (not_lt_of_ge le) (lt_add_of_pos_right _ (real_inner_self_pos.mpr
    (sub_ne_zero.mpr (Ne.symm h))))

/-- The test uses the fixed face translation. Its lower bound may
follow any translate of the template contained in the section. -/
theorem tightFace.compare (face : tightFace J T u s) (base : Body (Prod.fst '' J))
    (k : IsCompact J) (kt : IsCompact T) (nt : T.Nonempty)
    {g h : Y → ℝ} (cg : Continuous g) (ch : Continuous h) (pos : ∀ z ∈ frontier T, h z < g z) :
    ∃ a < base.support 0 u, ∀ x ∈ Prod.fst '' J, a < ⟪u,x⟫ →
      ∀ r : Y, shifted T r ⊆ sliceAt J x →
      ∀ z ∈ sliceAt J x \ shifted T r, h (z+r) ≤ g (z+s) := by
  let H := (copyGraph J T ×ˢ (Prod.snd '' J)) ∩
    {p : (X × Y) × Y | (p.1.1,p.2) ∈ J} ∩
    {p | p.2+p.1.2 ∉ interior T} ∩ {p | g (p.2+s) ≤ h (p.2+p.1.2)}
  have kh : IsCompact H := (((((copyGraph_compact k nt).prod (k.image continuous_snd)).inter_right
    (k.isClosed.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).inter_right
    (isOpen_interior.isClosed_compl.preimage (continuous_snd.add (continuous_snd.comp continuous_fst)))).inter_right
    (isClosed_le (cg.comp (continuous_snd.add continuous_const))
      (ch.comp (continuous_snd.add (continuous_snd.comp continuous_fst)))))
  have gap (p : (X × Y) × Y) (hp : p ∈ H) : ⟪u,p.1.1⟫ < base.support 0 u := by
    rcases p with ⟨⟨x,r⟩,z⟩
    obtain ⟨⟨⟨⟨hr,_⟩,hz⟩,out⟩,bad⟩ := hp
    have hx : x ∈ Prod.fst '' J := ⟨(x,z),hz,rfl⟩
    have le := base.le_support 0 u hx
    rw [sub_zero] at le
    refine le.lt_of_ne fun e => ?_
    have eq := face x hx e
    have rs : r = s := by
      apply shift_unique kt nt
      rw [← eq]
      rintro _ ⟨w,hw,rfl⟩
      exact hr w hw
    subst r
    have mem : z ∈ shifted T s := eq ▸ (show z ∈ sliceAt J x from hz)
    have ht : z+s ∈ T := by
      obtain ⟨v,hv,rfl⟩ := mem
      simpa using hv
    exact (pos _ ⟨subset_closure ht,out⟩).not_ge bad
  obtain ⟨a,ha,bd⟩ : ∃ a < base.support 0 u, ∀ p ∈ H, ⟪u,p.1.1⟫ ≤ a := by
    by_cases ne : H.Nonempty
    · obtain ⟨p,hp,m⟩ := kh.exists_isMaxOn ne
        ((innerSL ℝ u).continuous.comp (continuous_fst.comp continuous_fst)).continuousOn
      exact ⟨_,gap p hp,fun _ h => m h⟩
    exact ⟨_,sub_lt_self _ zero_lt_one,fun p hp => (ne ⟨p,hp⟩).elim⟩
  refine ⟨a,ha,?_⟩
  intro x _ ax r sub z hz
  by_contra! h
  apply ax.not_ge
  apply bd ((x,r),z)
  exact ⟨⟨⟨⟨fun w hw => sub ⟨w,hw,rfl⟩,⟨(x,z),hz.1,rfl⟩⟩,hz.1⟩,
    fun m => hz.2 ⟨z+r,interior_subset m,add_sub_cancel_right _ _⟩⟩,h.le⟩

/-- A fixed translate of a test positive on the boundary is positive on
the entire excess, for every admissible shift in a sufficiently high cap. -/
theorem tightFace.shell (face : tightFace J T u s) (base : Body (Prod.fst '' J))
    (k : IsCompact J) (kt : IsCompact T) (nt : T.Nonempty)
    {g : Y → ℝ} (cg : Continuous g) {c : ℝ} (pos : ∀ z ∈ frontier T, c < g z) :
    ∃ a < base.support 0 u, ∀ x ∈ Prod.fst '' J, a < ⟪u,x⟫ →
      ∀ r : Y, shifted T r ⊆ sliceAt J x → ∀ z ∈ sliceAt J x \ shifted T r, c ≤ g (z+s) :=
  face.compare base k kt nt cg (continuous_const (y := c)) pos

end Matheron.Boundary
