import ThickInterior

/-! A rational majorant tending to zero forces point sections throughout
the support face, even when no common shape exists. -/
open Set MeasureTheory Filter Module
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E" => EuclideanSpace ℝ (Fin 6)
variable {K P Q : Set E} {p : E →ₗ[ℝ] X}
variable {q : E →ₗ[ℝ] ↥(commonPlane P Q)} {C T : Set ↥(commonPlane P Q)}

theorem thick_contact_lower (hK : Body K) (sum : K = P+Q)
    (k : IsCompact P) (v : Convex ℝ P) (dq : finrank ℝ (directions Q) = 4)
    (dim : finrank ℝ (commonPlane P Q) = 2)
    (ker : LinearMap.ker p = directions Q) (ret : ∀ z : commonPlane P Q, q z = z)
    (kc : IsCompact C) (vc : Convex ℝ C) (nc : C.Nonempty)
    {u a : X} (ha : a ∈ p '' P) (top : ∀ x ∈ p '' P, ⟪u,x⟫ ≤ ⟪u,a⟫)
    (two : (sliceAt (thickChart P p q C) a).Nontrivial) :
    ∃ c > (0:ℝ), ∀ t : ℝ, 2 ≤ t → c ≤ t * areaMean (thickChart P p q C) u t := by
  obtain ⟨y,hy,full⟩ := thick_interior hK sum v dq dim ker ret nc
  apply single_contact _ (thick_compact k kc) (thick_convex v vc) dim _ _ two hy full
  · rw [thick_base nc]
    exact projected_body hK sum k v dq ker
  · rwa [thick_base nc]
  · rwa [thick_base nc]

theorem point_sections_of_rational_bound (hK : Body K) (sum : K = P+Q)
    (k : IsCompact P) (v : Convex ℝ P) (dq : finrank ℝ (directions Q) = 4)
    (dim : finrank ℝ (commonPlane P Q) = 2)
    (ker : LinearMap.ker p = directions Q) (ret : ∀ z : commonPlane P Q, q z = z)
    (kc : IsCompact C) (vc : Convex ℝ C) (nc : C.Nonempty)
    {u : X} {A B : Polynomial ℝ} {M : ℝ}
    (nz : ∀ t : ℝ, B.eval t ≠ 0)
    (pos : ∀ t : ℝ, 0 ≤ A.eval t / B.eval t)
    (lim : Tendsto (fun t => A.eval t / B.eval t) atTop (𝓝 0))
    (up : ∀ᶠ t : ℝ in atTop, areaMean (thickChart P p q C) u t ≤ A.eval t / B.eval t * M) :
    ∀ a ∈ p '' P, (∀ x ∈ p '' P, ⟪u,x⟫ ≤ ⟪u,a⟫) →
      ∃ z, sliceAt (thickChart P p q C) a = {z} := by
  intro a ha top
  have one : (sliceAt (thickChart P p q C) a).Subsingleton := by
    intro i hi j hj
    by_contra two
    obtain ⟨b,hb,bd⟩ := thick_contact_lower hK sum k v dq dim ker ret kc vc nc ha top
      ⟨i,hi,j,hj,two⟩
    have h := (Edge.flat_of_even_or_nonneg nz (.inr pos) lim).mul_const M
    rw [zero_mul] at h
    apply hb.not_ge
    apply ge_of_tendsto h
    filter_upwards [up,eventually_ge_atTop (2:ℝ)] with t ht ht'
    rw [mul_assoc]
    exact (bd t ht').trans (mul_le_mul_of_nonneg_left ht (by linarith))
  have mem : a ∈ Prod.fst '' (thickChart P p q C) := by rwa [thick_base nc]
  obtain ⟨⟨x,z⟩,hz,rfl⟩ := mem
  exact ⟨z,Subset.antisymm (fun _ h => one h hz) (singleton_subset_iff.mpr hz)⟩

end Matheron.Boundary
