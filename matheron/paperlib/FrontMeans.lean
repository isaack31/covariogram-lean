import VanishingSector
import MeanFrame

/-! Only the two tilted volume means remain at a vanishing ratio.
The projected domains and positivity of the sections follow from
the sum and difference in the original coordinates. -/
open Set MeasureTheory Filter Metric Matheron.Surface Matheron.Boundary Matheron.Liu
open scoped ENNReal Pointwise Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact.Facet
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Axes" => OrthonormalBasis (Fin 2) ℝ X
local notation "Frame" => (E ≃L[ℝ] (X × Y))
variable {K L P Q : Set E} {D : Set X} {hD : Body D} {n : X} {e : Frame} {b : C(E,ℝ)}


def FrontMean (J : Set E) (e : Frame) (D : Set X) (n : X) : Prop :=
  ∃ x ∈ D, supportsAt D x n ∧ Tendsto (tiltedMean D n (fibreVolume (e '' J))) atTop
    (𝓝 (fibreVolume (e '' J) x))

private theorem front_peak (hD : Body D) (poles : GoodPoles D n) {p : X}
    (hp : p ∈ D) (peak : supportsAt D p n) :
    ∀ x ∈ D, ⟪n,x⟫ = hD.support 0 n → x = p := by
  obtain ⟨⟨a,ha,top,reg⟩,_⟩ := poles
  have eq := reg.1 p hp (le_antisymm (top _ hp) (peak _ ha))
  intro x hx ex
  rw [eq]
  apply reg.1 x hx
  refine le_antisymm (top _ hx) ?_
  rw [ex]
  change ⟪n,a⟫ ≤ supportValue D 0 n
  simpa only [sub_zero] using hD.le_support 0 n ha

theorem front_of_continuous (hK : Body K) (hD : Body D) (poles : GoodPoles D n)
    (proj : Prod.fst '' (e '' K) = D) {p : X} (hp : p ∈ D) (peak : supportsAt D p n)
    (ct : ContinuousWithinAt (fibreVolume (e '' K)) D p) : FrontMean K e D n := by
  subst D
  exact ⟨p,hp,peak,volume_mean (hK.compact.image e.continuous) hD
    (front_peak hD poles hp peak) ct⟩

theorem FrontMean.contact (mean : FrontMean K e D n) (hK : Body K)
    (hD : Body D) (poles : GoodPoles D n) (proj : Prod.fst '' (e '' K) = D)
    (sum : K = Q+P) (ker : ∀ x, (e x).1 = 0 ↔ x ∈ directions Q) :
    RealContact K e D hD n := by
  obtain ⟨y,hy,face,avg⟩ := mean
  refine ⟨hK,proj,y,?_,front_peak hD poles hy face,avg⟩
  rw [← proj] at hy
  obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := hy
  rw [sum] at hx
  obtain ⟨q,hq,p,hp,rfl⟩ := hx
  exact sum_fibre_pos hK sum ker hq hp rfl

theorem moved_sum (sum : K = P+Q) (q : E) :
    move K q = Q + (P + {-q}) := by
  rw [← add_assoc,add_comm Q,← sum,add_singleton]
  simp only [move,sub_eq_add_neg]

def FrontLimit (K L : Set E) (e : Frame) (D : Set X) (q : E) (n : X) : Prop :=
  FrontMean (move K q) e D n ∧ FrontMean (move L (-q)) e D n

/-- Both means are taken at the front. No assumption is made at the
opposite pole, and the original projections need only agree up to translation. -/
theorem direction_of_zero_set (hK : Body K) (hL : Body L)
    (sum : K = P + summand b) (diff : L = P - summand b)
    (ker : ∀ x, (e x).1 = 0 ↔ x ∈ directions (summand b))
    (hd : Body ((fun x => (e x).1) '' P))
    (B : Axes) (G : AngularPatch (surface (body hd))) (coord : G.x = tilt B)
    (unit : G.F ⊆ sphere (0:X) 1)
    (regular : ∀ y ∈ G.F, 7/8 ≤ ⟪B 0,y⟫ ∧ GoodPoles ((fun x => (e x).1) '' P) y)
    {q : E} (hq : q ∈ summand b)
    (mass : surface (body hd) {y ∈ G.start |
      FrontLimit K L e ((fun x => (e x).1) '' P) q y ∧
      VanishingRatio ((fun x => (e x).1) '' P) y} ≠ 0) : DirectionTest K L b := by
  obtain ⟨ka,la⟩ := moved_projection sum diff ker hq
  apply unshift_test hK hL (q := q)
  apply ScaledAt.fixed
  refine vanishing_test ker B G coord unit regular ?_ mass ?_
  · exact fun _ h => h.1
  rintro y ⟨hy,⟨a,c⟩,ratio⟩
  have poles := (regular y (G.sub hy)).2
  exact ⟨a.contact (moved_body hK _) hd poles ka (moved_sum sum q) ker,
    c.contact (moved_body hL _) hd poles la
      (moved_sum (diff.trans (sub_eq_add_neg _ _)) (-q)) (by rw [Mean.dir_neg]; exact ker),ratio⟩

end Matheron.Contact.Facet
