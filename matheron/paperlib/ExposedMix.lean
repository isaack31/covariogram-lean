import ProductPlane
import ThinGrid

/-! A full section over a single exposed base point forces mixing to
preserve the vertical subspace. Noncentrality of a planar base then
determines the entire induced projection. -/
open Set Filter Module Matheron.Contact Matheron.Boundary Matheron.Fibre Matheron.Mean
open scoped Pointwise Topology RealInnerProductSpace
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "D" => (X × X)
local notation "R" => (D →ₗ[ℝ] D)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "Coords" => (D × X)
variable {I J H : Set D} {F : Family I} {G : Family J} {r : R} {x u : X} {c : D}

theorem vertical_kernel (mix : Mix r H) (sup : supportsAt (base H) x u)
    (uniq : ∀ y ∈ base H, supportsAt (base H) y u → y = x)
    (full : (interior (sliceAt H x)).Nonempty) (z : X) : (r (0,z)).1 = 0 := by
  let T := (LinearMap.fst ℝ X X).comp (r.comp (LinearMap.inr ℝ X X))
  obtain ⟨b,hb⟩ := full.mono interior_subset
  let f := Homeomorph.subRight b
  have sub : f '' sliceAt H x ⊆ LinearMap.ker T := by
    rintro _ ⟨a,ha,rfl⟩
    let d := (r (0,a-b)).1
    have right : x+d ∈ base H := by
      have m := mix (x,a) ha (x,b) hb
      rw [Prod.mk_sub_mk,sub_self] at m
      exact ⟨_,m,rfl⟩
    have left : x-d ∈ base H := by
      have m := mix (x,b) hb (x,a) ha
      rw [Prod.mk_sub_mk,sub_self,show ((0,b-a):D) = -(0,a-b) by simp,map_neg] at m
      exact ⟨_,m,by simp [d,sub_eq_add_neg]⟩
    have lo := sup _ left
    rw [inner_sub_right] at lo
    have eq := uniq _ right fun y hy => (sup y hy).trans (by rw [inner_add_right]; linarith)
    exact add_left_cancel (eq.trans (add_zero _).symm)
  have top : LinearMap.ker T = ⊤ := by
    apply Submodule.eq_top_of_nonempty_interior'
    apply Nonempty.mono (interior_mono sub)
    rw [← f.image_interior]
    exact full.image f
  exact show z ∈ LinearMap.ker T by rw [top]; exact Submodule.mem_top

theorem section_vertical_kernel (i : F.idx) (j : G.idx)
    (body : Body (F.sets i + G.sets j)) (mix : Mix r (verticalSum J (F.sets i))) :
    ∀ z : X, (r (0,z)).1 = 0 := by
  have eq : base (verticalSum J (F.sets i)) = base J :=
    verticalSum_base J (F.shape i).nonempty
  have full : (interior (sliceAt (verticalSum J (F.sets i)) (G.point j))).Nonempty := by
    have sec : sliceAt (verticalSum J (F.sets i)) (G.point j) =
        (F.sets i + G.sets j) + {G.shift j} := by
      rw [show sliceAt (verticalSum J (F.sets i)) (G.point j) = sliceAt J (G.point j) + F.sets i
        from verticalSum_section _ _ _,G.section_eq]
      change G.sets j + {G.shift j} + F.sets i = _
      ac_rfl
    let f := Homeomorph.addRight (G.shift j)
    rw [sec]
    have incl : f '' (F.sets i + G.sets j) ⊆ (F.sets i + G.sets j) + {G.shift j} := by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,hx,_,rfl,rfl⟩
    apply Nonempty.mono (interior_mono incl)
    rw [← f.image_interior]
    exact body.full.image f
  apply DoubleTilt.vertical_kernel (u := normal j) mix _ _ full
  · rw [eq]
    exact (G.exposed j).2.1
  rw [eq]
  exact (G.exposed j).2.2

/-- After preservation of the vertical plane, mixing induces a planar
projection. The image of its retained component cannot have a centre. -/
theorem base_projection (k : IsCompact H) (v : Convex ℝ H) (n : H.Nonempty)
    (no : ¬ HasCentre (base H)) (id : ∀ y, r (r y) = r y) (mix : Mix r H)
    (eq : H = mirror r '' H + {c}) (zero : ∀ z : X, (r (0,z)).1 = 0) :
    ∀ y, (r y).1 = y.1 := by
  let t := (LinearMap.fst ℝ X X).comp r
  let b := t.comp (LinearMap.inl ℝ X X)
  have through (y : D) : t y = b y.1 := by
    change t y = t (y.1,0)
    rw [← sub_eq_zero,← map_sub,show y-(y.1,0) = (0,y.2) by ext <;> simp]
    exact zero _
  have asym : ¬ HasCentre (t '' H) := by
    rintro ⟨d,hd⟩
    apply no
    apply centre_of_closed (d+c.1)
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz,h⟩ := (hd _).mp (mem_image_of_mem t hy)
    let w := y + r (z-y)
    have mem : mirror r w + c ∈ H := by
      rw [eq]
      exact ⟨_,⟨w,mix z hz y hy,rfl⟩,_,rfl,rfl⟩
    refine ⟨_,mem,?_⟩
    change (r z).1 = d - (r y).1 at h
    simp only [w,mirror_apply,map_add,map_sub,id,Prod.fst_add,Prod.fst_sub,h]
    abel
  have fixed (y : D) : t y ∈ LinearMap.ker (b - LinearMap.id) := by
    change b (r y).1 - t y = 0
    rw [← through,show t (r y) = t y from congrArg Prod.fst (id y),sub_self]
  have top : LinearMap.ker (b - LinearMap.id) = ⊤ := by
    apply plane_spanned (by simp) (k.image t.continuous_of_finiteDimensional)
      (v.linear_image t) (n.image t) asym
    rintro _ ⟨a,_,rfl⟩ _ ⟨d,_,rfl⟩
    exact Submodule.sub_mem _ (fixed a) (fixed d)
  intro y
  have mem : y.1 ∈ LinearMap.ker (b - LinearMap.id) := by rw [top]; exact Submodule.mem_top
  exact (through y).trans (sub_eq_zero.mp (show b y.1 - y.1 = 0 from mem))

end Matheron.DoubleTilt
