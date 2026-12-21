import SectionScales
import ShellTest

/-! The projected summand, thickened in the common plane. The second
coordinate can be any linear retraction onto that plane. -/
open Set MeasureTheory Filter Module
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E" => EuclideanSpace ℝ (Fin 6)
variable {K P Q : Set E} {p : E →ₗ[ℝ] X}
variable {q : E →ₗ[ℝ] ↥(commonPlane P Q)} {C T : Set ↥(commonPlane P Q)}

def thickChart (P : Set E) (p : E →ₗ[ℝ] X) {W : Submodule ℝ E}
    (q : E →ₗ[ℝ] W) (C : Set W) : Set (X × W) :=
  (fun z : E × W => (p z.1,q z.1+z.2)) '' (P ×ˢ C)

theorem thick_compact (k : IsCompact P) (kc : IsCompact C) :
    IsCompact (thickChart P p q C) :=
  (k.prod kc).image ((p.continuous_of_finiteDimensional.comp continuous_fst).prodMk
    ((q.continuous_of_finiteDimensional.comp continuous_fst).add continuous_snd))

theorem thick_base (nc : C.Nonempty) : Prod.fst '' (thickChart P p q C) = p '' P := by
  obtain ⟨b,hb⟩ := nc
  ext x
  constructor
  · rintro ⟨_,⟨⟨a,z⟩,⟨ha,_⟩,rfl⟩,rfl⟩
    exact ⟨a,ha,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨_,⟨(a,b),⟨ha,hb⟩,rfl⟩,rfl⟩

theorem thick_slice (ker : LinearMap.ker p = directions Q)
    (ret : ∀ z : commonPlane P Q, q z = z) (x : E) (hx : x ∈ P) :
    sliceAt (thickChart P p q C) (p x) = q x +ᵥ (sectionAt P (commonPlane P Q) x + C) := by
  ext z
  constructor
  · rintro ⟨⟨a,b⟩,⟨ha,hb⟩,eq⟩
    change (p a,q a+b) = (p x,z) at eq
    obtain ⟨pa,hz⟩ := Prod.mk.inj eq
    have mem : a-x ∈ directions Q := by
      rw [← ker,LinearMap.mem_ker,map_sub,pa,sub_self]
    let w : commonPlane P Q := ⟨a-x,Submodule.subset_span ⟨a,ha,x,hx,rfl⟩,mem⟩
    have sw : w ∈ sectionAt P (commonPlane P Q) x := by
      change x+(a-x) ∈ P
      simpa using ha
    refine ⟨w+b,⟨w,sw,b,hb,rfl⟩,?_⟩
    have e : q a-q x = w := by rw [← map_sub]; exact ret w
    change q x+(w+b) = z
    rw [← hz,← e]
    abel
  · rintro ⟨_,⟨w,hw,b,hb,rfl⟩,rfl⟩
    refine ⟨(x+w,b),⟨hw,hb⟩,?_⟩
    have pw : p w = 0 := LinearMap.mem_ker.mp (ker.symm ▸ w.property.2)
    change (p (x+w),q (x+w)+b) = (p x,q x+(w+b))
    rw [map_add,map_add,pw,ret,add_zero,add_assoc]

theorem thick_area (ker : LinearMap.ker p = directions Q)
    (ret : ∀ z : commonPlane P Q, q z = z) (x : E) (hx : x ∈ P) :
    volume.real (sliceAt (thickChart P p q C) (p x)) = area P C x := by
  rw [thick_slice ker ret x hx,measureReal_def,measure_vadd]
  rfl

theorem thick_detectable (hK : Body K) (sum : K = P+Q)
    (k : IsCompact P) (v : Convex ℝ P) (dq : finrank ℝ (directions Q) = 4)
    (dim : finrank ℝ (commonPlane P Q) = 2)
    (ker : LinearMap.ker p = directions Q) (ret : ∀ z : commonPlane P Q, q z = z)
    (kc : IsCompact C) (vc : Convex ℝ C) (nc : C.Nonempty)
    (ht : 0 < volume.real T) (all : fits (thickChart P p q C) T)
    (no : ¬ Splits (K-K)) (u : X) : detectable (thickChart P p q C) T u := by
  have base : Body (Prod.fst '' (thickChart P p q C)) := by
    rw [thick_base nc]
    exact projected_body hK sum k v dq ker
  have kj : IsCompact (thickChart P p q C) := thick_compact k kc
  have lo (x : E) (hx : x ∈ P) : volume.real T ≤ area P C x := by
    have hy : p x ∈ Prod.fst '' (thickChart P p q C) := by
      rw [thick_base nc]; exact mem_image_of_mem _ hx
    obtain ⟨s,sub⟩ := all (p x) hy
    rw [← thick_area ker ret x hx,← shifted_volume T s]
    exact measureReal_mono sub (sliceAt_compact kj _).measure_lt_top.ne
  have hi := excessMass_integrable kj T
  unfold detectable
  rw [thick_base nc] at base hi ⊢
  exact (split_or_tilt hK sum k v dq dim kc vc nc ht lo base hi
    (fun x hx => congrArg (fun a => a-volume.real T) (thick_area ker ret x hx)) u).resolve_left no

end Matheron.Boundary
