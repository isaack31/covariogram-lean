import PolygonNormals
import UnequalSides
import SquareFamilies

/-! The polygon branch of the horizontal test is automatic on the
actual selected quotient. There is no assumption on the other base. -/
open Set Module Matheron.Fibre.Modes Matheron.Fibre.Modes.Horizontal
open scoped Pointwise
noncomputable section
namespace Matheron.Contact.Facet
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "Form" => (E →ₗ[ℝ] ℝ)
variable {l r : Form} {K L P Q : Set E} {π : E →ₗ[ℝ] Base}
variable {n m : RealTest}

private theorem Longer.neg_right (h : Longer P l r) : Longer P l (-r) := by
  obtain ⟨p,hp,x,hx,y,hy,wide,eq,range,α,β,len,bot⟩ := h
  refine ⟨p,hp,y,hy,x,hx,wide.trans_eq eq.symm,eq.symm,?_, -β,-α,?_,?_⟩
  · rw [eq]
    exact range
  · simp only [LinearMap.neg_apply]
    linarith
  intro t ht et
  obtain ⟨a,b⟩ := bot _ ht et
  exact ⟨neg_le_neg b,neg_le_neg a⟩

private theorem longer_of_span (k : IsCompact (π '' P)) (ne : (π '' P).Nonempty)
    (gt : faceSpan (π '' P) (-n) m < faceSpan (π '' P) n m) :
    Longer P (n.toLinearMap.comp π) (m.toLinearMap.comp π) := by
  obtain ⟨a,ha,b,hb,_,e⟩ := face_extrema k ne n m
  obtain ⟨p,hp,q,_,bot,f⟩ := face_extrema k ne (-n) m
  have level : n a = n b := contact_value ha hb
  have range (t) (ht : t ∈ π '' P) : n t ∈ Icc (n p) (n b) :=
    ⟨by simpa using hp.2 t ht,hb.2 _ ht⟩
  have low (t) (ht : t ∈ π '' P) (et : n t = n p) : m t ∈ Icc (m p) (m q) := by
    refine bot _ ⟨ht,fun w hw => ?_⟩
    rw [neg_apply,neg_apply,et]
    exact hp.2 _ hw
  rw [e,f] at gt
  have wide : n p < n b := by
    apply lt_of_le_of_ne (range b hb.1).1
    intro eq
    have left := (low a ha.1 (level.trans eq.symm)).1
    have right := (low b hb.1 eq.symm).2
    linarith
  obtain ⟨p₀,hp₀,ep⟩ := hp.1
  obtain ⟨x,hx,ex⟩ := hb.1
  obtain ⟨y,hy,ey⟩ := ha.1
  refine ⟨p₀,hp₀,x,hx,y,hy,?_,?_,?_,m p,m q,?_,?_⟩
  · change n (π p₀) < n (π x)
    rwa [ep,ex]
  · change n (π y) = n (π x)
    rwa [ey,ex]
  · intro t ht
    change n (π t) ∈ Icc (n (π p₀)) (n (π x))
    rw [ep,ex]
    exact range _ (mem_image_of_mem π ht)
  · change m q - m p < m (π x) - m (π y)
    rwa [ex,ey]
  intro t ht et
  apply low (π t) (mem_image_of_mem π ht)
  exact (show n (π t) = n (π p₀) from et).trans (congrArg n ep)

private theorem orient (k : IsCompact (π '' P)) (ne : (π '' P).Nonempty)
    (diff : faceSpan (π '' P) n m ≠ faceSpan (π '' P) (-n) m) :
    Longer P (n.toLinearMap.comp π) (m.toLinearMap.comp π) ∨
    Longer P (-(n.toLinearMap.comp π)) (m.toLinearMap.comp π) := by
  rcases lt_or_gt_of_ne diff with h | h
  · exact .inr (longer_of_span (n := -n) (m := m) k ne (by rwa [neg_neg]))
  exact .inl (longer_of_span k ne h)

theorem projected_asymmetry (hK : Body K) (sum : K = P+Q)
    (k : IsCompact P) (cv : Convex ℝ P) (ker : LinearMap.ker π = directions Q)
    (rank : finrank ℝ (directions Q) = 4) (asym : ¬ HasCentre ((directions Q).mkQ '' K)) :
    (interior (π '' P)).Nonempty ∧ ¬ HasCentre (π '' P) := by
  have sur : Function.Surjective π := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    have h := π.finrank_range_add_finrank_ker
    rw [ker,rank,finrank_euclideanSpace_fin] at h
    rw [show finrank ℝ Base = 2 by simp [Base,finrank_prod]]
    exact Nat.add_right_cancel (h.trans (show 6 = 2 + 4 from rfl))
  have src := projected_source hK sum k cv ker sur asym 0
  have full : (interior (π '' P)).Nonempty := by
    have h := src.full
    rw [image_image] at h
    exact h
  have bad : ¬ HasCentre (π '' P) := by
    intro c
    apply src.asymmetric
    have h := Fibre.centre_of_map (f := LinearMap.inl ℝ Base ℝ) c
    rw [image_image] at h
    exact h
  exact ⟨full,bad⟩

theorem unequal_of_normals (ker : LinearMap.ker π = directions Q)
    (compact : IsCompact (π '' P)) (ne : (π '' P).Nonempty)
    (axes : ∀ a b, n a = n b → m a = m b → a = b)
    (dn : faceSpan (π '' P) n m ≠ faceSpan (π '' P) (-n) m)
    (dm : faceSpan (π '' P) m n ≠ faceSpan (π '' P) (-m) n) :
    UnequalSides P Q := by
  let l := n.toLinearMap.comp π
  let r := m.toLinearMap.comp π
  have both (t : E) : l t = 0 ∧ r t = 0 ↔ t ∈ directions Q := by
    rw [← ker,LinearMap.mem_ker]
    change n (π t) = 0 ∧ m (π t) = 0 ↔ π t = 0
    exact ⟨fun h => axes _ _ (h.1.trans (map_zero n).symm) (h.2.trans (map_zero m).symm),
      fun e => by simp [e]⟩
  rcases orient compact ne dn with a | a <;> rcases orient compact ne dm with d | d
  · exact ⟨l,r,both,a,.inl d⟩
  · exact ⟨l,-r,by simpa only [LinearMap.neg_apply,neg_eq_zero] using both,a.neg_right,.inl d⟩
  · exact ⟨-l,r,by simpa only [LinearMap.neg_apply,neg_eq_zero] using both,a,.inl d.neg_right⟩
  exact ⟨-l,-r,by simpa only [LinearMap.neg_apply,neg_eq_zero] using both,a.neg_right,.inl d.neg_right⟩

/-- Coordinates on the quotient by the second summand. In the remaining
rank-four case the kernel condition already implies surjectivity. -/
def PolygonProjection (P Q : Set E) : Prop :=
  ∃ π : E →ₗ[ℝ] Base, LinearMap.ker π = directions Q ∧ Polygonal (π '' P)

theorem PolygonProjection.unequal (poly : PolygonProjection P Q)
    (hK : Body K) (sum : K = P+Q) (k : IsCompact P) (cv : Convex ℝ P)
    (rank : finrank ℝ (directions Q) = 4) (asym : ¬ HasCentre ((directions Q).mkQ '' K)) :
    UnequalSides P Q := by
  obtain ⟨π,ker,polygon⟩ := poly
  obtain ⟨full,bad⟩ := projected_asymmetry hK sum k cv ker rank asym
  have compact := k.image π.continuous_of_finiteDimensional
  have ne := full.mono interior_subset
  obtain ⟨n,m,axes,dn,dm⟩ := polygon.two_normals compact (cv.linear_image π) full bad
  exact unequal_of_normals ker compact ne axes dn dm

/-- Both original factors have polynomial horizontal dependence in the
polygonal case, for the same selected sequence. The conclusion contains
no hypothesis about angles, zeros, contact profiles or expansions. -/
theorem polygon_expansions (hK : Body K) (hL : Body L) {a b : C(E,ℝ)}
    (plane : PlaneOverlap K L (summand a) (summand b))
    (sel : Surface.SelectedRates hK hL a b)
    (pa : PolygonProjection (summand a) (summand b))
    (pb : PolygonProjection (summand b) (summand a))
    {f g : (E →L[ℝ] ℂ) → ℂ} {k : ℕ → ℕ} (F : Liu.Factorization K L f g)
    (hk : StrictMono k) (af : Liu.AxisGrowth f k a) (ag : Liu.AxisGrowth g k b) :
    (∀ p ∈ summand a, Liu.UniformExpansion (recentered f p) (Liu.horizontal a)) ∧
    (∀ q ∈ summand b, Liu.UniformExpansion (recentered g q) (Liu.horizontal b)) := by
  obtain ⟨s,da,db,_,na,nb,_⟩ := plane
  exact facet_expansions hK hL s.sum s.diff sel
    (pb.unequal hK (s.sum.trans (add_comm _ _)) s.right.1 s.right.2.1 da nb)
    (pa.unequal hK s.sum s.left.1 s.left.2.1 db na) F hk af ag

end Matheron.Contact.Facet
