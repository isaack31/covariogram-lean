import DeficitRays
import RearTransfer
import VolumeTrace

/-! The selected projection gives real contact limits at both poles
for both bodies, together with a strictly positive support ratio below
one, unless the zero-ratio test has already settled that side. -/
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
variable {K L P Q : Set E} {D : Set X} {hd : Body D} {n : X} {e : Frame} {b : C(E,ℝ)}

structure RealEnds (K L : Set E) (e : Frame) {D : Set X} (hd : Body D) (n : X) : Prop where
  ka : RealContact K e D hd n
  kb : RealContact K e D hd (-n)
  la : RealContact L e D hd n
  lb : RealContact L e D hd (-n)

def PositiveContact (K L : Set E) (e : Frame) {D : Set X} (hd : Body D) (n : X) : Prop :=
  RealEnds K L e hd n ∧ GoodPoles D (-n) ∧
  ∃ a ∈ Ioo (0:ℝ) 1, ∀ p ∈ D, ∀ q ∈ D,
    supportsAt D p n → supportsAt D q (-n) → SupportRatio D p q n a

theorem positive_contacts_ae (hK : Body K) (hL : Body L)
    (sum : K = P+Q) (diff : L = P-Q) (ker : ∀ x, (e x).1 = 0 ↔ x ∈ directions Q)
    {B : Axes} {G : AngularPatch (surface (body hd))} {θ : ℝ≥0∞}
    (d : DeficitOn hd B G θ) (q : E)
    (ka : Prod.fst '' (e '' move K q) = D) (la : Prod.fst '' (e '' move L (-q)) = D)
    (positive : ∀ᵐ n ∂(surface (body hd)).restrict G.start, FrontLimit K L e D q n → PositiveRear D n) :
    ∀ᵐ n ∂(surface (body hd)).restrict G.start,
      PositiveContact (move K q) (move L (-q)) e hd n := by
  have hi := moved_body hK q
  have hj := moved_body hL (-q)
  have both := (front_mean_ae hd hi ka).and (front_mean_ae hd hj la)
  filter_upwards [ae_restrict_mem G.compact.measurableSet,d.support_ratios,
    ae_restrict_of_ae both,positive,d.rear_ae both] with n hn data f pos back
  have good := d.2.2.2.1 n (G.sub hn)
  have poles := good.2.1
  have unit := mem_sphere_zero_iff_norm.mp (d.2.2.1 (G.sub hn))
  have fk := f.1 unit poles.1
  have fl := f.2 unit poles.1
  obtain ⟨a,ha,ratio,comp⟩ := data
  obtain ⟨p,hp,peak,_⟩ := poles.1
  obtain ⟨z,hz,eq,_⟩ := hd.max_support 0 (-n)
  rw [sub_zero] at eq
  have rear : supportsAt D z (-n) := by
    intro w hw
    have le := hd.le_support 0 (-n) hw
    rwa [eq,sub_zero] at le
  obtain ⟨pa,reg⟩ := pos ⟨fk,fl⟩ p hp z hz peak rear a ha (comp p hp z hz peak rear)
  have neg : ‖-n‖ = 1 := by rwa [norm_neg]
  have rev : GoodPoles D (-n) :=
    ⟨⟨z,hz,rear,reg⟩,by rw [neg_neg]; exact unique_face hd unit good.2.2.1⟩
  have g := back a pa ratio
  have rk := g.1 neg rev.1
  have rl := g.2 neg rev.1
  have kl := moved_sum sum q
  have ll := moved_sum (diff.trans (sub_eq_add_neg _ _)) (-q)
  have ker' : ∀ x, (e x).1 = 0 ↔ x ∈ directions (-Q) := by rw [Mean.dir_neg]; exact ker
  exact ⟨⟨fk.contact hi hd poles ka kl ker,rk.contact hi hd rev ka kl ker,
    fl.contact hj hd poles la ll ker',rl.contact hj hd rev la ll ker'⟩,rev,a,⟨pa,ha.2⟩,comp⟩

end Matheron.Contact.Facet
