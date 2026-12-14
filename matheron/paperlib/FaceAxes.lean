import LensMaximum
import PolygonCentre

open Set Filter MeasureTheory
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

variable {D : Set Base} {n τ : RealTest} {a b x : Base}


/-- An independent tangent coordinate exists for every nonzero normal. -/
theorem transverse (hn : n ≠ 0) : ∃ τ : RealTest, ∀ u v, n u = n v → τ u = τ v → u = v := by
  have split (p : Base) : n p = p.1*n (1,0) + p.2*n (0,1) := by
    have e : p = p.1 • ((1,0):Base) + p.2 • ((0,1):Base) := by ext <;> simp
    exact (congrArg n e).trans (by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul])
  by_cases h : n (1,0) = 0
  · have g : n (0,1) ≠ 0 := by
      intro z
      apply hn
      apply ContinuousLinearMap.ext
      intro p
      rw [split p,h,z]
      simp
    refine ⟨ContinuousLinearMap.fst ℝ ℝ ℝ,fun u v e f => Prod.ext f ?_⟩
    rw [split,split v,h,mul_zero,mul_zero,zero_add,zero_add] at e
    exact mul_right_cancel₀ g e
  · refine ⟨ContinuousLinearMap.snd ℝ ℝ ℝ,fun u v e f => Prod.ext ?_ f⟩
    change u.2 = v.2 at f
    rw [split,split v,f] at e
    exact mul_right_cancel₀ h (add_right_cancel e)

theorem contact_value (ha : a ∈ contacts D n) (hb : b ∈ contacts D n) :
    n a = n b := le_antisymm (hb.2 _ ha.1) (ha.2 _ hb.1)

theorem contact_segment (cv : Convex ℝ D)
    (axes : ∀ u v, n u = n v → τ u = τ v → u = v)
    (ha : a ∈ contacts D n) (hb : b ∈ contacts D n)
    (e : n x = n a) (i : τ x ∈ Icc (τ a) (τ b)) : x ∈ contacts D n := by
  obtain ⟨p,hp,u⟩ := (convex_contacts cv n).isPreconnected.intermediate_value
    ha hb τ.continuous.continuousOn i
  exact axes p x ((contact_value hp ha).trans e.symm) u ▸ hp

theorem transverse_neg (axes : ∀ u v, n u = n v → τ u = τ v → u = v) :
    ∀ u v, (-n) u = (-n) v → τ u = τ v → u = v :=
  fun u v e => axes u v (by simpa using e)

theorem faces_of_eq_span (k : IsCompact D) (cv : Convex ℝ D) (ne : D.Nonempty)
    (axes : ∀ u v, n u = n v → τ u = τ v → u = v)
    (eq : faceSpan D n τ = faceSpan D (-n) τ) :
    ∃ s : Base, ∀ x, x ∈ contacts D n ↔ s-x ∈ contacts D (-n) := by
  obtain ⟨a,ha,b,hb,A,e⟩ := face_extrema k ne n τ
  obtain ⟨p,hp,q,hq,B,f⟩ := face_extrema k ne (-n) τ
  rw [e,f] at eq
  refine ⟨a+q,fun x => ⟨fun h => ?_,fun h => ?_⟩⟩
  · apply contact_segment cv (transverse_neg axes) hp hq
    · have u : n q = n p := by simpa using contact_value hq hp
      simp only [neg_apply,map_sub,map_add]
      rw [contact_value h ha,u]
      ring
    · obtain ⟨i,j⟩ := A x h
      rw [map_sub,map_add]
      constructor <;> linarith
  · apply contact_segment cv axes ha hb
    · have u := contact_value h hq
      simp only [neg_apply,map_sub,map_add] at u
      linarith
    · obtain ⟨i,j⟩ := B _ h
      rw [map_sub,map_add] at i j
      constructor <;> linarith

def Polygonal (D : Set Base) : Prop :=
  ∃ V : Set Base, V.Finite ∧ D = convexHull ℝ V

/-- A projected length is needed only in one coordinate independent
of each normal. The two opposite segments can both be points. -/
theorem Polygonal.centre (poly : Polygonal D) (k : IsCompact D) (cv : Convex ℝ D)
    (full : (interior D).Nonempty)
    (eq : ∀ n : RealTest, n ≠ 0 → ∀ τ : RealTest,
      (∀ u v, n u = n v → τ u = τ v → u = v) → faceSpan D n τ = faceSpan D (-n) τ) :
    ∃ s : Base, ∀ x, x ∈ D ↔ s-x ∈ D := by
  apply centre_of_faces k cv full poly
  intro n hn
  obtain ⟨τ,axes⟩ := transverse hn
  exact faces_of_eq_span k cv (full.mono interior_subset) axes (eq n hn τ axes)

end Matheron.Fibre.Modes.Horizontal
