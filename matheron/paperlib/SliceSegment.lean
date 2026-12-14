import BoundaryWitness

open Set Module MeasureTheory Metric
open scoped Pointwise
noncomputable section
namespace Matheron.Slice
open Boundary
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "E₆" => EuclideanSpace ℝ (Fin 6)

/-- A centre of a segment exchanges the two endpoints. It suffices
to know that it reflects both of them back into the segment. -/
private theorem ends {a x c : Plane} (ha : c-a ∈ segment ℝ a x)
    (hx : c-x ∈ segment ℝ a x) : c-a = x := by
  obtain ⟨r,s,hr,_,h,e⟩ := ha
  obtain ⟨t,u,_,hu,k,f⟩ := hx
  have ea : c-a-x = r • (a-x) := by
    rw [← e, smul_sub]
    calc
      _ = r • a + s • x - (r+s) • x := by rw [h,one_smul]
      _ = _ := by rw [add_smul]; abel
  have ex : c-x-a = u • (x-a) := by
    rw [← f, smul_sub]
    calc
      _ = t • a + u • x - (t+u) • a := by rw [k,one_smul]
      _ = _ := by rw [add_smul]; abel
  have zero : (r+u) • (a-x) = 0 := by
    rw [add_smul,← ea,← neg_sub x a,smul_neg,← ex]
    abel
  apply sub_eq_zero.mp
  rw [ea]
  rcases smul_eq_zero.mp zero with z|z
  · rw [show r = 0 by linarith,zero_smul]
  · rw [z,smul_zero]

variable {K L P Q : Set E₆} {p : E₆ →ₗ[ℝ] Plane}
local notation "W" => (directions P ⊓ directions Q : Submodule ℝ E₆)

private theorem end_area (k : IsCompact P) (ker : LinearMap.ker p = directions Q)
    {T : Set W} (kt : IsCompact T) (sym : -T = T)
    {a x : E₆} (ha : a ∈ P) (hx : x ∈ P)
    (centre : HasCentre (P ∩ p ⁻¹' segment ℝ (p a) (p x))) :
    area P T a ≤ area P T x := by
  obtain ⟨c,h⟩ := centre
  have ra := (h a).mp ⟨ha,left_mem_segment ℝ _ _⟩
  have rx := (h x).mp ⟨hx,right_mem_segment ℝ _ _⟩
  have e : p (c-a) = p x := by
    rw [map_sub]
    apply ends
    · rw [← map_sub]; exact ra.2
    · rw [← map_sub]; exact rx.2
  let w : W := ⟨c-a-x,Submodule.subset_span ⟨_,ra.1,x,hx,rfl⟩,
    by rw [← ker]; exact LinearMap.mem_ker.mpr (by rw [map_sub,e,sub_self])⟩
  have sub : {w} + -(sectionAt P W a) ⊆ sectionAt P W x := by
    rintro _ ⟨z,hz,b,hb,rfl⟩
    rw [mem_singleton_iff.mp hz]
    have b0 : p (b:E₆) = 0 := LinearMap.mem_ker.mp (ker.symm ▸ b.property.2)
    have m : a + ((-b:W):E₆) ∈ P ∩ p ⁻¹' segment ℝ (p a) (p x) := by
      refine ⟨hb,?_⟩
      change p (a + -(b:E₆)) ∈ segment ℝ (p a) (p x)
      rw [map_add,map_neg,b0,neg_zero,add_zero]
      exact left_mem_segment ℝ _ _
    change x + (c-a-x+(b:E₆)) ∈ P
    rw [show x + (c-a-x+(b:E₆)) = c - (a + -(b:E₆)) by abel]
    exact ((h _).mp m).1
  have lower : w +ᵥ (-(sectionAt P W a + T)) ⊆ sectionAt P W x + T := by
    rw [neg_add,sym]
    have shift : {w} + (-(sectionAt P W a) + T) = w +ᵥ (-(sectionAt P W a) + T) := by
      rw [singleton_add]
      rfl
    rw [← shift,← add_assoc]
    exact Set.add_subset_add sub (Set.Subset.refl _)
  have f := measureReal_mono (μ := volume) lower ((section_compact k W x).add kt).measure_lt_top.ne
  rw [measureReal_def,measure_vadd,Measure.measure_neg] at f
  exact f

/-- If every nontrivial segment in the interior of the base gives a
centrally symmetric restriction, the six-dimensional pair is a product.
The boundary fibres are not assumed continuous, full, or centred. -/
theorem product_of_central_segments (hK : Body K) (hL : Body L)
    (eq : covariogram K = covariogram L) (bad : ¬ Equivalent K L)
    (sum : K = P+Q) (k : IsCompact P) (v : Convex ℝ P) (dq : finrank ℝ (directions Q) = 4)
    (d : finrank ℝ W = 2) (ker : LinearMap.ker p = directions Q)
    (full : (interior (p '' P)).Nonempty)
    (central : ∀ a ∈ interior (p '' P), ∀ x ∈ interior (p '' P), a ≠ x →
      HasCentre (P ∩ p ⁻¹' segment ℝ a x)) : ProductPair K L := by
  obtain ⟨y,iy⟩ := full
  obtain ⟨a,ha,rfl⟩ := interior_subset iy
  let T := closedBall (0 : W) 1
  have kt : IsCompact T := isCompact_closedBall _ _
  have nt : T.Nonempty := ⟨0,mem_closedBall_self zero_le_one⟩
  have sym : -T = T := by ext z; simp [T,Metric.mem_closedBall]
  have pos : 0 < area P T a := by
    have low : ball (0 : W) 1 ⊆ sectionAt P W a + T := by
      intro b hb
      exact ⟨0,by simpa [sectionAt] using ha,b,ball_subset_closedBall hb,zero_add _⟩
    apply lt_of_lt_of_le _ (measureReal_mono (μ := volume) low
      ((section_compact k W a).add kt).measure_lt_top.ne)
    exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne'
      (measure_mono low |>.trans_lt ((section_compact k W a).add kt).measure_lt_top).ne
  let D := {x | x ∈ P ∧ area P T a ≤ area P T x}
  have cover : interior (p '' P) ⊆ p '' D := by
    intro z hz
    by_cases h : p a = z
    · exact ⟨a,⟨ha,le_rfl⟩,h⟩
    obtain ⟨x,hx,rfl⟩ := interior_subset hz
    exact ⟨x,⟨hx,end_area k ker kt sym ha hx (central (p a) iy (p x) hz h)⟩,rfl⟩
  have closed : IsClosed (p '' D) :=
    ((compact_superlevel k kt _).image p.continuous_of_finiteDimensional).isClosed
  have all := closure_minimal cover closed
  rw [(v.linear_image p).closure_interior_eq_closure_of_nonempty_interior ⟨_,iy⟩] at all
  apply productPair_of_uniform hK hL eq bad sum k v dq
  refine uniform_of_interior_min k v ker d kt (convex_closedBall _ _) nt pos ?_ ha iy le_rfl
  intro x hx
  obtain ⟨z,⟨hz,le⟩,e⟩ := all (subset_closure ⟨x,hx,rfl⟩)
  have m : x-z ∈ W := ⟨Submodule.subset_span ⟨x,hx,z,hz,rfl⟩,
    by rw [← ker]; exact LinearMap.mem_ker.mpr (by rw [map_sub,e,sub_self])⟩
  rw [area_eq_of_sub_mem m]
  exact le

end Matheron.Slice
