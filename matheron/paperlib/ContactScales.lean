import SectionScales
import FaceTilt

/-! The two-scale criterion with geometric contacts. One scale supplies
the interpolation nodes and the other the target. -/
open Set MeasureTheory Module Filter Polynomial
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {K P Q : Set E₆} {p : E₆ →ₗ[ℝ] Plane} {T : Set ↥(commonPlane P Q)}

/-- The contact assumption is imposed only on the supporting face.
The sections at other points need only contain translates. -/
theorem scale_at_contact (base : Body (p '' P)) (k : IsCompact P)
    (d : finrank ℝ (commonPlane P Q) = 2) (kt : IsCompact T) (vt : Convex ℝ T)
    (inside : ∀ x ∈ P, ∃ z : commonPlane P Q, {z} + T ⊆ sectionAt P (commonPlane P Q) x)
    (ker : LinearMap.ker p = directions Q) (u : Plane)
    (face : ∀ x ∈ P, ⟪u,p x⟫ = supportValue (p '' P) 0 u →
      ∃ z : commonPlane P Q, sectionAt P (commonPlane P Q) x = {z} + T)
    {a : ℝ} (pa : 0 < a) (ha : a ≤ 1) :
    (∀ t, volume.real T ≤ scaleMean P p T u a t) ∧
      Tendsto (scaleMean P p T u a) atTop (𝓝 (volume.real T)) := by
  let S := ((1-a)/a) • T
  have ks : IsCompact S := kt.smul _
  have i : IntegrableOn (baseArea P p S) (p '' P) := by
    simpa only [sub_zero] using excess_integrable k ks ker 0
  have pos := sq_pos_of_pos pa
  have lo : ∀ y ∈ p '' P, volume.real T / a^2 ≤ baseArea P p S y := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz⟩ := inside x hx
    rw [baseArea_eq ker x hx,div_le_iff₀ pos,mul_comm]
    exact Mean.scale_lower d (section_compact k _ x) kt vt hz pa ha
  constructor
  · intro t
    rw [scaleMean,mul_comm]
    exact (div_le_iff₀ pos).mp (tilted_mono_const base u i lo t)
  have sup (b : ℝ) (_ : volume.real T / a^2 < b) :
      IsCompact {x | x ∈ p '' P ∧ b ≤ baseArea P p S x} :=
    base.compact.inter_right (upperSemicontinuous_iff_isClosed_preimage.mp (baseArea_usc k ks ker) b)
  have lim := tilted_face_limit base u i lo sup (by
    rintro _ ⟨x,hx,rfl⟩ eq
    obtain ⟨z,hz⟩ := face x hx eq
    rw [le_div_iff₀ pos,mul_comm,baseArea_eq ker x hx,area,hz]
    exact (Mean.scale_translate d vt z pa ha).le)
  have l := lim.const_mul (a^2)
  rw [mul_div_cancel₀ _ pos.ne'] at l
  exact l

/-- Finite interpolation data for target A and repeated scale B.
The common weight can absorb arbitrary nonzero normalization factors. -/
def ScaleRows (A B : ℝ → ℝ) : Prop :=
  ∃ (s : Finset ℝ) (i : ℝ) (p q r : ℝ → ℝ[X]) (w : ℝ → ℝ),
    (∀ t, (p t).degree < s.card) ∧ (∀ t, w t ≠ 0) ∧
    (∀ t, (r i).eval t ≠ 0) ∧ (∀ t, ∀ j ∈ s, (q j).eval t ≠ 0) ∧
    (∀ t, ∀ j ∈ s, (p t).eval j * (q j).eval t = w t * B t * (r j).eval t) ∧
    (∀ t, (p t).eval i * (q i).eval t = w t * A t * (r i).eval t)

private theorem ScaleRows.ratio {A B : ℝ → ℝ} (h : ScaleRows A B) (nz : ∀ t, B t ≠ 0) :
    ∃ U V : ℝ[X], (∀ t, V.eval t ≠ 0) ∧ ∀ t, U.eval t / V.eval t = A t / B t := by
  obtain ⟨s,i,p,q,r,w,deg,hw,den,num,row,col⟩ := h
  obtain ⟨U,V,nv,eq⟩ := Edge.scale_ratio s id i p q r (fun t => w t * A t)
    (fun t => w t * B t) (fun _ _ _ _ h => h) deg den num
    (fun t => mul_ne_zero (hw t) (nz t)) row col
  exact ⟨U,V,nv,fun t => (eq t).trans (mul_div_mul_left _ _ (hw t))⟩

private theorem ratio_of_rows {A B : ℝ → ℝ} (hA : ∀ t, A t ≠ 0) (hB : ∀ t, B t ≠ 0)
    (h : ScaleRows A B ∨ ScaleRows B A) :
    ∃ U V : ℝ[X], (∀ t, V.eval t ≠ 0) ∧ ∀ t, U.eval t / V.eval t = A t / B t := by
  rcases h with h | h
  · exact h.ratio hB
  obtain ⟨U,V,_,eq⟩ := h.ratio hA
  refine ⟨V,U,?_,fun t => ?_⟩
  · intro t zero
    apply div_ne_zero (hB t) (hA t)
    rw [← eq t,zero,zero_div]
  · simpa only [inv_div] using congrArg (fun z : ℝ => z⁻¹) (eq t)

/-- A face of translated templates, the interpolation rows in either
order and a cross identity suffice for splitting. -/
theorem split_of_scale_contacts (hK : Body K) (sum : K = P+Q)
    (k : IsCompact P) (v : Convex ℝ P) (dq : finrank ℝ (directions Q) = 4)
    (d : finrank ℝ (commonPlane P Q) = 2)
    (kt : IsCompact T) (vt : Convex ℝ T)
    (hc : 0 < volume.real T)
    (inside : ∀ x ∈ P, ∃ z : commonPlane P Q, {z} + T ⊆ sectionAt P (commonPlane P Q) x)
    (ker : LinearMap.ker p = directions Q) (u : Plane)
    (face : ∀ x ∈ P, ⟪u,p x⟫ = supportValue (p '' P) 0 u →
      ∃ z : commonPlane P Q, sectionAt P (commonPlane P Q) x = {z} + T)
    {a b : ℝ} (hb : 0 < b) (ab : b < a) (ha : a ≤ 1)
    (rows : ScaleRows (scaleMean P p T u a) (scaleMean P p T u b) ∨
      ScaleRows (scaleMean P p T u b) (scaleMean P p T u a))
    (cross : ∀ t, scaleMean P p T u a (-t) * scaleMean P p T u b t =
      scaleMean P p T u a t * scaleMean P p T u b (-t)) :
    Splits (K-K) := by
  have base := projected_body hK sum k v dq ker
  have nt : T.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn] at hc
    simp at hc
  obtain ⟨fa,la⟩ := scale_at_contact base k d kt vt inside ker u face (hb.trans ab) ha
  obtain ⟨fb,lb⟩ := scale_at_contact base k d kt vt inside ker u face hb (ab.le.trans ha)
  have nz (t) := (hc.trans_le (fb t)).ne'
  exact split_of_nested_scales hK sum k v dq d kt vt nt hc inside ker u hb ab ha
    (ratio_of_rows (fun t => (hc.trans_le (fa t)).ne') nz rows)
    (fun t => (div_eq_div_iff (nz _) (nz _)).mpr (cross t)) la lb

end Matheron.Boundary
