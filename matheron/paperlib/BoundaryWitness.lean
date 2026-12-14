import BoundaryTest

open Set Module MeasureTheory Filter
open scoped Pointwise Topology ENNReal
noncomputable section
namespace Matheron.Boundary
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {K L P Q : Set E₆} {p : E₆ →ₗ[ℝ] Plane}
    {T : Set ↥(directions P ⊓ directions Q : Submodule ℝ E₆)} {c : ℝ}

/-- If the lower bound is attained above even one interior point of
the base, root concavity propagates equality right up to the boundary. -/
theorem uniform_of_interior_min (k : IsCompact P) (v : Convex ℝ P)
    (ker : LinearMap.ker p = directions Q)
    (d : finrank ℝ (directions P ⊓ directions Q : Submodule ℝ E₆) = 2)
    (kt : IsCompact T) (vt : Convex ℝ T) (nt : T.Nonempty)
    (hc : 0 < c) (lo : ∀ x ∈ P, c ≤ area P T x)
    {a : E₆} (ha : a ∈ P) (ia : p a ∈ interior (p '' P)) (up : area P T a ≤ c) :
    UniformVolume P (directions Q) := by
  let W := directions P ⊓ directions Q
  have same (x) (hx : x ∈ P) : volume (sectionAt P W x + T) = ENNReal.ofReal c := by
    have tend : Tendsto (fun r : ℝ => p a + r • (p a - p x)) (𝓝[>] 0) (𝓝 (p a)) := by
      have h : Continuous (fun r : ℝ => p a + r • (p a - p x)) := by fun_prop
      have j := h.continuousWithinAt (s := Ioi 0) (x := 0)
      unfold ContinuousWithinAt at j
      simpa only [zero_smul,add_zero] using j
    obtain ⟨r,⟨y,hy,ey⟩,hr⟩ := ((tend.eventually (mem_interior_iff_mem_nhds.mp ia)).and
      self_mem_nhdsWithin).exists
    change 0 < r at hr
    let t := r / (1 + r)
    have ht : 0 < t := by unfold t; positivity
    have lt : 0 < 1-t := sub_pos.mpr ((div_lt_one (by linarith : 0 < 1+r)).mpr (by linarith))
    let z := t • x + (1-t) • y
    have hz : z ∈ P := v hx hy ht.le lt.le (by ring)
    have h : t + (1-t) = 1 := by ring
    have eq : p z = p a := by
      have j : (1-t)*r = t := by
        unfold t
        field_simp
        ring
      dsimp only [z]
      rw [map_add,map_smul,map_smul,ey,smul_add,← mul_smul,j,smul_sub]
      rw [show t • p x + ((1-t) • p a + (t • p a - t • p x)) =
        t • p a + (1-t) • p a by abel,← add_smul,h,one_smul]
    have m : z-a ∈ W := ⟨Submodule.subset_span ⟨z,hz,a,ha,rfl⟩,
      by rw [← ker]; exact LinearMap.mem_ker.mpr (by rw [map_sub,eq,sub_self])⟩
    have b := (root_concave k v d kt vt nt).2 hx hy ht.le lt.le h
    change t * Real.sqrt (area P T x) + (1-t) * Real.sqrt (area P T y) ≤
      Real.sqrt (area P T z) at b
    rw [area_eq_of_sub_mem m] at b
    have j : area P T x = c := by
      apply le_antisymm _ (lo _ hx)
      by_contra! hgt
      nlinarith only [b,Real.sqrt_le_sqrt up,
        mul_pos ht (sub_pos.mpr (Real.sqrt_lt_sqrt hc.le hgt)),
        mul_nonneg lt.le (sub_nonneg.mpr (Real.sqrt_le_sqrt (lo _ hy)))]
    rw [← j,area,measureReal_def,ENNReal.ofReal_toReal
      ((section_compact k _ x).add kt).measure_lt_top.ne]
  exact ⟨a,ha,T,kt,vt,nt,by rw [same _ ha]; exact (ENNReal.ofReal_pos.mpr hc).ne',
    fun x hx => (same _ hx).trans (same _ ha).symm⟩

/-- A boundary certificate using supporting half-spaces. Their restrictions
must cut out one boundary section. A direction into the base on which
each form is nondecreasing supplies the interior witness. The index set
can be finite. No symmetry of T or variation formula is used. -/
theorem product_of_supports (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L)
    (sum : K = P+Q) (k : IsCompact P) (v : Convex ℝ P) (dq : finrank ℝ (directions Q) = 4)
    (d : finrank ℝ (directions P ⊓ directions Q : Submodule ℝ E₆) = 2)
    (ker : LinearMap.ker p = directions Q)
    (kt : IsCompact T) (vt : Convex ℝ T) (nt : T.Nonempty)
    {μ : Measure Plane} (support : frontier (p '' P) ⊆ μ.support)
    (hc : 0 < c) (bound : ∀ᵐ y ∂μ, ∃ x ∈ P, p x = y ∧ c ≤ area P T x)
    {a b : E₆} (ha : a ∈ P) (top : area P T a ≤ c)
    (hb : b ∈ directions P) (inside : p (a+b) ∈ interior (p '' P))
    {ι : Type} (f : ι → E₆ →ₗ[ℝ] ℝ) (s : ι → ℝ)
    (valid : ∀ x ∈ P, ∀ i, f i x ≤ s i)
    (cut : ∀ u ∈ (directions P ⊓ directions Q : Submodule ℝ E₆), (∀ i, f i (a+u) ≤ s i) → a+u ∈ P)
    (step : ∀ i, 0 ≤ f i b) : ProductPair K L := by
  let W := directions P ⊓ directions Q
  obtain ⟨x,hx,ex⟩ := interior_subset inside
  have hw : x-(a+b) ∈ W := by
    refine ⟨?_,by rw [← ker]; exact LinearMap.mem_ker.mpr (by rw [map_sub,ex,sub_self])⟩
    rw [← sub_sub]
    exact (directions P).sub_mem (Submodule.subset_span ⟨x,hx,a,ha,rfl⟩) hb
  let w : W := ⟨_,hw⟩
  have inc : {w} + sectionAt P W x ⊆ sectionAt P W a := by
    rintro _ ⟨u,hu,z,hz,rfl⟩
    rw [mem_singleton_iff.mp hu]
    refine cut (↑(w+z)) (w+z).property ?_
    intro i
    have e : a+((w+z : W) : E₆) = (x+z)-b := by
      change a+(x-(a+b)+(z:E₆)) = _
      abel
    rw [e,map_sub]
    exact (sub_le_self _ (step i)).trans (valid _ hz i)
  apply productPair_of_uniform hK hL eq bad sum k v dq
  have low := lower_of_boundary k v (by rw [ker]) d kt vt nt support bound
  refine uniform_of_interior_min k v ker d kt vt nt hc low hx (by rwa [ex]) (le_trans ?_ top)
  have incl : w +ᵥ (sectionAt P W x + T) ⊆ sectionAt P W a + T := by
    rw [show w +ᵥ (sectionAt P W x + T) = {w} + (sectionAt P W x + T) by rw [singleton_add]; rfl]
    rw [← add_assoc]
    exact Set.add_subset_add inc (Subset.refl T)
  have m := measure_mono (μ := volume) incl
  rw [measure_vadd] at m
  exact ENNReal.toReal_mono ((section_compact k _ a).add kt).measure_lt_top.ne m

end Matheron.Boundary
