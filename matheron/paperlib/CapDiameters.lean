import ArcAngles
import NormalSlopes
import StripLength

/-! The area measure of the original body controls the diameter of
its chords. No density for that measure or smoothness of the boundary
is assumed. -/
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "E" => EuclideanSpace ℝ (Fin 2)

open Matheron.Surface InnerProductGeometry

theorem surface_congr {K U W : Set E} (hK : Body K)
    (agree : ∀ v : E, ‖v‖ = 1 → (v ∈ U ↔ v ∈ W)) :
    surface (body hK) U = surface (body hK) W := by
  have emb := MeasurableEmbedding.subtype_coe
    (isClosed_sphere (x := (0:E)) (ε := 1)).measurableSet
  rw [surface,emb.map_apply,emb.map_apply]
  congr 1
  ext v
  exact agree _ (mem_sphere_zero_iff_norm.mp v.property)

namespace ArcChart

variable (A : ArcChart) {K U : Set E} {r : ℝ}

theorem mass_as_length (hK : Body K) (pr : 0 < r)
    (shear : 8 * |A.q| * r ≤ 1) (cap : CapWindow (A.e 1) r U) :
    ∃ s t : ℝ, r/2 ≤ s ∧ r/2 ≤ t ∧ max s t ≤ 4*r ∧
      (surface (body hK)).real U = (μH[1] (A.strip K (-s) t)).toReal := by
  obtain ⟨a,b,pa,pb,ab,lo,hi,cut⟩ := cap
  let R := a/b
  have eq : surface (body hK) U = surface (body hK) (A.cone R) := by
    apply surface_congr
    intro v hv
    have e := A.e.sum_sq_inner_right v
    rw [Fin.sum_univ_two,hv,one_pow] at e
    exact (cut v hv).trans (slope_of_cut e pa pb ab)
  have pos : 0 < R := pr.trans_le lo
  have bound : |A.q*R| ≤ 1/4 := by
    rw [abs_mul,abs_of_pos pos]
    linarith only [mul_le_mul_of_nonneg_left (show R ≤ 2*r from hi) (abs_nonneg A.q),shear]
  obtain ⟨minQ,maxQ⟩ := abs_le.mp bound
  have frac (u : ℝ) (hu : 1/2 ≤ u) (hv : u ≤ 2) : r/2 ≤ R/u ∧ R/u ≤ 4*r := by
    have pu : 0 < u := by linarith
    change r ≤ R at lo
    change R ≤ 2*r at hi
    rw [le_div_iff₀ pu,div_le_iff₀ pu]
    constructor <;> nlinarith
  have s := frac (1-A.q*R) (by linarith) (by linarith)
  have t := frac (1+A.q*R) (by linarith) (by linarith)
  refine ⟨_,_,s.1,t.1,max_le s.2 t.2,?_⟩
  rw [measureReal_def,eq,surface_length hK (A.cone_open R),A.normal_strip K pos bound]

theorem chord_estimate (hK : Body K) {c : E} (hp : A.p ∈ K) (hc : c ∈ K)
    (mid : A.abscissa c = 0) (above : ∀ y ∈ K, 0 ≤ A.depth y)
    {h : ℝ} (ph : 0 < h) (deep : 2*h ≤ A.depth c) (pr : 0 < r) (small : r ≤ 1/4)
    (shear : 8 * |A.q| * r ≤ 1) (cap : CapWindow (A.e 1) r U) :
    (1/8)*min ((surface (body hK)).real U) (h/r) ≤ diam (A.chord K h) ∧
      diam (A.chord K h) ≤ 4*((surface (body hK)).real U + h/r) := by
  have k := hK.compact.image A.continuous_coords
  have cv := A.image_convex hK.convex
  have top : (0,0) ∈ A.coords '' K := ⟨_,hp,A.origin⟩
  have ctr : (0,A.depth c) ∈ A.coords '' K := ⟨_,hc,by rw [coords,mid]⟩
  have nonneg : ∀ w ∈ A.coords '' K, 0 ≤ w.2 := by
    rintro _ ⟨y,hy,rfl⟩
    exact above y hy
  obtain ⟨s,t,hs,ht,bnd,eq⟩ := A.mass_as_length hK pr shear cap
  obtain ⟨_,a,_,l,left⟩ := extreme_supports k ⟨_,top⟩ (-s)
  obtain ⟨b,_,u,_,right⟩ := extreme_supports k ⟨_,top⟩ t
  have est := A.strip_length hK.compact hK.convex (by linarith : -s < t) l u
    (fun z hz => (left z hz).2) (fun z hz => (right z hz).1)
    (by rw [neg_neg]; linarith) (by
      rw [neg_neg]
      linarith only [mul_le_mul_of_nonneg_left bnd (abs_nonneg A.q),shear])
  obtain ⟨U',L,pt,pt',ends,width⟩ := chord_ends k cv top ctr ph deep
  rw [A.chord_diameter hK.compact hK.convex hp hc mid ph deep,width,eq]
  obtain ⟨d,rp,maxR⟩ := u
  obtain ⟨e,lp,maxL⟩ := l
  exact cap_from_contacts (y := -a) cv top ctr ph pr deep nonneg rp (by simpa using lp)
    ht ((le_max_right _ _).trans bnd) hs ((le_max_left _ _).trans bnd) maxR
    (fun p h => by simpa only [neg_mul,mul_neg,neg_neg] using maxL p h) pt pt' ends
    (by linarith [est.1]) (by linarith [est.2])

end ArcChart
end Matheron.Contact
