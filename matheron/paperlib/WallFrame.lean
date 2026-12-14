import WallSections

open Set Metric MeasureTheory Filter ConvexBody
open scoped Pointwise RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron.Wall
open Mean Surface
open Module Fibre.Modes
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {K P Q : Set E₆} (c : Frame P Q)

/-- A Euclidean choice of coordinates on the base, leaving the vertical
coordinates and their area measure unchanged. -/
def coordinates (b : Base ≃ₗ[ℝ] Plane) : Panel ≃ₗ[ℝ] Product :=
  b.prodCongr (LinearEquiv.refl ℝ Plane)

def enlarged (c : Frame P Q) (T : ConvexBody Plane) :=
  grow (c.flat '' P) (T : Set Plane)

theorem enlarged_base (b : Base ≃ₗ[ℝ] Plane) (T : ConvexBody Plane) :
    base (coordinates b '' enlarged c T) = (b.toLinearMap.comp c.p) '' P := by
  ext u
  constructor
  · rintro ⟨_,⟨_,⟨_,⟨x,hx,rfl⟩,⟨y,z⟩,⟨hy,_⟩,rfl⟩,rfl⟩,rfl⟩
    change y = 0 at hy
    refine ⟨x,hx,?_⟩
    change b (c.p x) = b (c.p x + y)
    rw [hy,add_zero]
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨z,hz⟩ := T.nonempty
    refine ⟨_,⟨_,⟨_,⟨x,hx,rfl⟩,(0,z),⟨rfl,hz⟩,rfl⟩,rfl⟩,?_⟩
    change b (c.p x + 0) = b (c.p x)
    rw [add_zero]

theorem enlarged_asym (hK : Body K) (sum : K = P+Q)
    (asym : ¬ HasCentre ((directions Q).mkQ '' K)) (b : Base ≃ₗ[ℝ] Plane)
    (T : ConvexBody Plane) : ¬ HasCentre (base (coordinates b '' enlarged c T)) := by
  rw [enlarged_base]
  rintro ⟨s,hs⟩
  obtain ⟨x,hx⟩ := hK.full.mono interior_subset
  rw [sum] at hx
  obtain ⟨_,_,a,ha,_⟩ := hx
  obtain ⟨z,hz⟩ := c.chart.surjective ((b.symm s,0),0)
  have f : c.p z = b.symm s := congrArg (fun r : Space => r.1.1) hz
  apply asym
  let d := (directions Q).mkQ (z+a+a)
  suffices g : ∀ x ∈ (directions Q).mkQ '' K, d-x ∈ (directions Q).mkQ '' K from
    ⟨d,fun x => ⟨g x,fun hx => sub_sub_cancel d x ▸ g _ hx⟩⟩
  unfold d
  rw [sum]
  rintro _ ⟨_,⟨u,hu,w,hw,rfl⟩,rfl⟩
  obtain ⟨y,hy,ey⟩ := (hs _).mp (mem_image_of_mem (b.toLinearMap.comp c.p) hu)
  have j : c.p y = b.symm s - c.p u := by
    change b (c.p y) = s - b (c.p u) at ey
    apply b.injective
    rw [map_sub,b.apply_symm_apply,ey]
  refine ⟨y+w,⟨y,hy,w,hw,rfl⟩,?_⟩
  rw [← map_sub,← sub_eq_zero,← map_sub]
  apply LinearMap.mem_ker.mp
  rw [Submodule.ker_mkQ,← c.kp,LinearMap.mem_ker]
  simp only [map_add,map_sub,show c.p w = c.p a from c.swap.same ha w hw,f,j]
  abel

theorem enlarged_full (v : Convex ℝ P) (n : P.Nonempty)
    (r : finrank ℝ (directions P) = 4) (T : ConvexBody Plane) :
    (interior (enlarged c T)).Nonempty := by
  have full : (interior (c.flat '' P)).Nonempty := by
    rw [(v.linear_image c.flat).interior_nonempty_iff_affineSpan_eq_top]
    have hn : (affineSpan ℝ (c.flat '' P) : Set Panel).Nonempty :=
      (n.image c.flat).mono (subset_affineSpan ℝ _)
    rw [← AffineSubspace.direction_eq_top_iff_of_nonempty hn,direction_affineSpan]
    let m := c.flat.comp (directions P).subtype
    have inj : Function.Injective m := by
      intro x y he
      have z (x : directions P) : c.q x = 0 := LinearMap.mem_ker.mp (c.kq.symm ▸ x.property)
      apply Subtype.ext
      apply c.inj
      change ((c.p x,c.q x),c.z x) = ((c.p y,c.q y),c.z y)
      have u : (c.p x,c.z x) = (c.p y,c.z y) := he
      rw [z x,z y,show c.p x = c.p y from congrArg Prod.fst u,
        show c.z x = c.z y from congrArg Prod.snd u]
    let g : directions P ≃ₗ[ℝ] Panel :=
      LinearEquiv.ofInjectiveOfFinrankEq m inj (by simp [r,Panel,Base,Plane,finrank_prod])
    have incl : directions P ≤ (vectorSpan ℝ (c.flat '' P)).comap c.flat := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,y,hy,rfl⟩
      rw [SetLike.mem_coe,Submodule.mem_comap,map_sub]
      exact vsub_mem_vectorSpan ℝ (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    apply top_unique
    intro w _
    obtain ⟨x,rfl⟩ := g.surjective w
    exact incl x.property
  obtain ⟨z,hz⟩ := T.nonempty
  have trans : IsOpenMap (fun x : Panel => x + (0,z)) := (Homeomorph.addRight _).isOpenMap
  apply (full.image (fun x => x + (0,z))).mono
  apply (trans.image_interior_subset _).trans
  apply interior_mono
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,hx,(0,z),⟨rfl,hz⟩,rfl⟩

end Matheron.Wall
