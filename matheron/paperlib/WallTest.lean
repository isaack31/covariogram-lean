import WallBoundary
import WallUniform

open Set Metric MeasureTheory Filter ConvexBody
open scoped Pointwise RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron.Wall
open Mean Surface
open Module Fibre.Modes

def leastArea (J : Set Product) := sInf (fibre J '' base J)

/-- Either of the two boundary criteria. The signed integral is taken
against a simultaneous parametrization of boundary points and normals. -/
def Passes (J : Set Product) : Prop :=
  (∃ c : ℝ, BoundaryValue J c) ∨
    ∃ (q : Body (base J)) (D : BoundaryFrame q), boundaryIntegral D (leastArea J) ≤ 0

/-- The selected boundary parametrization does not affect the test. -/
theorem boundaryIntegral_unique {H : Set Four} (h : Body H) (e : Four ≃ₗ[ℝ] Product)
    (a : Confined h (proj e)) {q : Body (base (e '' H))} (D F : BoundaryFrame q) (c : ℝ) :
    boundaryIntegral D c = boundaryIntegral F c :=
  ((excess_derivative h e D a c).derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
    ((excess_derivative h e F a c).derivWithin (uniqueDiffWithinAt_Ioi 0))

theorem constant_of_passes {H : Set Four} (h : Body H) (e : Four ≃ₗ[ℝ] Product)
    (a : Confined h (proj e)) (bad : ¬ HasCentre (base (e '' H))) (test : Passes (e '' H)) :
    ∃ c : ℝ, ∀ x ∈ base (e '' H), fibre (e '' H) x = c := by
  have k : IsCompact (e '' H) := h.compact.image e.toLinearMap.continuous_of_finiteDimensional
  have v : Convex ℝ (e '' H) := h.convex.linear_image e.toLinearMap
  have full : (interior (e '' H)).Nonempty :=
    (h.full.image e).mono (e.toContinuousLinearEquiv.isOpenMap.image_interior_subset H)
  have q : Body (base (e '' H)) := ⟨base_convex v,base_compact k,
    (full.image Prod.fst).mono (isOpenMap_fst.image_interior_subset _)⟩
  rcases test with ⟨c,hc⟩|⟨b,D,le⟩
  · obtain ⟨D⟩ := boundary_frame (by decide : 1 ≤ 2) q
    obtain ⟨p,lo⟩ := lower_of_trace D k v hc
    exact ⟨c,constant_of_test h e D a bad p lo (test_zero D k hc).le⟩
  · have l : 0 ∈ lowerBounds (fibre (e '' H) '' base (e '' H)) := by
      rintro _ ⟨_,_,rfl⟩
      exact measureReal_nonneg
    have pos : 0 ≤ leastArea (e '' H) :=
      le_csInf ((b.full.mono interior_subset).image _) l
    exact ⟨_,constant_of_test h e D a bad pos
      (fun x hx => csInf_le ⟨0,l⟩ (mem_image_of_mem _ hx)) le⟩

/-- Transfer the weak support statement of the mean-fibre theorem
to any Euclidean realization of the horizontal coordinates. -/
theorem panel_constant {R : Set Panel} (v : Convex ℝ R) (k : IsCompact R)
    (full : (interior R).Nonempty) (o : OddOnWall R) (b : Base ≃ₗ[ℝ] Plane)
    (bad : ¬ HasCentre (base (coordinates b '' R))) (test : Passes (coordinates b '' R)) :
    ∃ a : ℝ, ∀ x ∈ base (coordinates b '' R), fibre (coordinates b '' R) x = a := by
  let g : Four ≃ₗ[ℝ] Panel := LinearEquiv.ofFinrankEq _ _
    (by simp [Four,Panel,Base,Plane,finrank_prod])
  let e := g.trans (coordinates b)
  let H := g.symm '' R
  have h : Body H := ⟨v.linear_image g.symm.toLinearMap,
    k.image g.symm.toLinearMap.continuous_of_finiteDimensional,
    (full.image g.symm).mono (g.symm.toContinuousLinearEquiv.isOpenMap.image_interior_subset R)⟩
  have confined : Confined h (proj e) := by
    obtain ⟨A,u,w⟩ := o g
    rw [show A = body h from ConvexBody.ext u] at w
    intro f hf zero
    apply w f hf
    intro y hy
    apply zero y
    intro x hx
    have eq : (g x).1 = 0 := b.injective (by rw [map_zero];exact hx)
    have m : g.symm (0,(g x).2) = x := by rw [← eq,Prod.mk.eta,g.symm_apply_apply]
    exact m ▸ hy (g x).2
  have t : e '' H = coordinates b '' R := by
    change (fun u => coordinates b (g u)) '' (g.symm '' R) = _
    simp only [image_image,g.apply_symm_apply]
  rw [← t] at bad test ⊢
  exact constant_of_passes h e confined bad test

local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {K L P Q : Set E₆}

private theorem enlarged_properties (c : Frame P Q) (T : ConvexBody Plane)
    (v : Convex ℝ P) (k : IsCompact P) : Convex ℝ (enlarged c T) ∧ IsCompact (enlarged c T) :=
  ⟨(v.linear_image c.flat).add ((convex_singleton _).prod T.convex),
    grow_compact (k.image c.flat.continuous_of_finiteDimensional) T.isCompact⟩

theorem product_of_test (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (bad : ¬ Equivalent K L) (sum : K = P+Q) (k : IsCompact P) (v : Convex ℝ P)
    (dp : finrank ℝ (directions P) = 4) (dq : finrank ℝ (directions Q) = 4)
    (r : finrank ℝ (directions P ⊓ directions Q : Submodule ℝ E₆) = 2)
    (asym : ¬ HasCentre ((directions Q).mkQ '' K)) (c : Frame P Q)
    (T : ConvexBody Plane) (o : Horizontal (enlarged c T)) (b : Base ≃ₗ[ℝ] Plane)
    (test : Passes (coordinates b '' enlarged c T)) : ProductPair K L := by
  have n : P.Nonempty := by
    obtain ⟨x,hx⟩ := hK.full.mono interior_subset
    rw [sum] at hx
    obtain ⟨y,hy,_⟩ := hx
    exact ⟨y,hy⟩
  have full := enlarged_full c v n dp T
  obtain ⟨cv,cp⟩ := enlarged_properties c T v k
  have wall := o.onWall cp cv (full.mono interior_subset)
  obtain ⟨a,g⟩ := panel_constant cv cp full wall b (enlarged_asym c hK sum asym b T) test
  exact productPair_of_uniform hK hL eq bad sum k v dq (uniform c k n b T r full g)

/-- Proposition 11 on the selected pair. Either mean-enlarged family
suffices. The two support laws are obtained from the mean theorem. -/
theorem boundary_pair (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (bad : ¬ Equivalent K L) (overlap : PlaneOverlap K L P Q)
    (k : Balanced K P Q) (l : Balanced L P Q) (c : Frame P Q)
    {A B : Sheets} (u : A.panel = c.flat '' P) (v : B.panel = c.swap.flat '' Q)
    (b : Base ≃ₗ[ℝ] Plane) (test : Passes (coordinates b '' enlarged c B.mean) ∨
      Passes (coordinates b '' enlarged c.swap A.mean)) : ProductPair K L := by
  obtain ⟨s,dp,dq,r,ap,aq,_⟩ := overlap
  have pair := mean_pair hK hL s k l c u v
  have x := pair.testLeft
  have y := pair.testRight
  rw [u] at x
  rw [v] at y
  rcases test with left|right
  · exact product_of_test hK hL eq bad s.sum s.left.1 s.left.2.1 dp dq r ap c B.mean x b left
  · exact product_of_test hK hL eq bad (s.sum.trans (add_comm _ _)) s.right.1 s.right.2.1
      dq dp (by rw [inf_comm];exact r) aq c.swap A.mean y b right

/-- A nonempty planar body, nonconstant boundary area for arc length,
and a strictly positive signed test for every boundary parametrization. -/
def Obstruction (J : Set Product) : Prop :=
  (∃ q : Body (base J), Nonempty (BoundaryFrame q)) ∧
  (∀ a, ¬ BoundaryValue J a) ∧
  ∀ (q : Body (base J)) (D : BoundaryFrame q), 0 < boundaryIntegral D (leastArea J)

private theorem obstruction {c : Frame P Q} (b : Base ≃ₗ[ℝ] Plane) (T : ConvexBody Plane)
    (v : Convex ℝ P) (k : IsCompact P) (n : P.Nonempty) (r : finrank ℝ (directions P) = 4)
    (fail : ¬ Passes (coordinates b '' enlarged c T)) :
    Obstruction (coordinates b '' enlarged c T) := by
  have full := enlarged_full c v n r T
  have u := ((full.image (coordinates b)).mono
    ((coordinates b).toContinuousLinearEquiv.isOpenMap.image_interior_subset _))
  obtain ⟨cv,cp⟩ := enlarged_properties c T v k
  have q : Body (base (coordinates b '' enlarged c T)) :=
    ⟨base_convex (cv.linear_image (coordinates b).toLinearMap),
     base_compact (cp.image (coordinates b).toLinearMap.continuous_of_finiteDimensional),
     (u.image Prod.fst).mono (isOpenMap_fst.image_interior_subset _)⟩
  exact ⟨⟨q,boundary_frame (by decide) q⟩,fun a h => fail (Or.inl ⟨a,h⟩),
    fun z d => lt_of_not_ge fun le => fail (Or.inr ⟨z,d,le⟩)⟩

/-- No frame, choice of summands, or localization assumptions are supplied
by the caller. A failure of classification must pass both strict tests
in every adapted frame of the selected split. -/
theorem boundary_frontier (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (bad : ¬ Equivalent K L) (fail : ¬ ProductPair K L) :
    ∃ P Q, PlaneOverlap K L P Q ∧ Nonempty (Frame P Q) ∧
      ∀ c : Frame P Q, ∃ A B : Sheets, A.panel = c.flat '' P ∧ B.panel = c.swap.flat '' Q ∧
        ∀ b : Base ≃ₗ[ℝ] Plane, Obstruction (coordinates b '' enlarged c B.mean) ∧
          Obstruction (coordinates b '' enlarged c.swap A.mean) := by
  obtain ⟨P,Q,t,k,l⟩ := balanced_frontier hK hL eq bad fail
  refine ⟨P,Q,t,Frame.exists_frame t,fun c => ?_⟩
  have s := t.1
  obtain ⟨A,u⟩ := c.sheets hK s.sum s.left.1 s.left.2.1
  obtain ⟨B,v⟩ := c.swap.sheets hK (s.sum.trans (add_comm _ _)) s.right.1 s.right.2.1
  obtain ⟨z,hz⟩ := hK.full.mono interior_subset
  rw [s.sum] at hz
  obtain ⟨x,hx,y,hy,_⟩ := hz
  refine ⟨A,B,u,v,fun b => ?_⟩
  have no := mt (boundary_pair hK hL eq bad t k l c u v b) fail
  exact ⟨obstruction b B.mean s.left.2.1 s.left.1 ⟨x,hx⟩ t.2.1 (fun h => no (.inl h)),
    obstruction b A.mean s.right.2.1 s.right.1 ⟨y,hy⟩ t.2.2.1 (fun h => no (.inr h))⟩

end Matheron.Wall
