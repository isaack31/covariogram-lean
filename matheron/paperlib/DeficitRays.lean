import AtomicRays
import BothPoles

/-! In the residual analytic problem, any ratio in [0,1) at a
direction with both front means is positive almost everywhere on
the starting set. The rear contact there is automatically regular. -/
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


def PositiveRear (D : Set X) (n : X) : Prop :=
  ∀ p ∈ D, ∀ q ∈ D, supportsAt D p n → supportsAt D q (-n) →
    ∀ a ∈ Ico (0:ℝ) 1, SupportRatio D p q n a → 0 < a ∧ RegularPole D q (-n)

def ResidualProjection (K L P Q : Set E) : Prop :=
  ¬ UnequalSides P Q ∧ ∃ e : Frame, (∀ x, (e x).1 = 0 ↔ x ∈ directions Q) ∧
    let D := (fun x => (e x).1) '' P
    ∃ (hd : Body D) (B : Axes) (G : AngularPatch (surface (body hd))) (θ : ℝ≥0∞),
      DeficitOn hd B G θ ∧ ∀ q ∈ Q, Prod.fst '' (e '' move K q) = D ∧
        Prod.fst '' (e '' move L (-q)) = D ∧
        ∀ᵐ n ∂(surface (body hd)).restrict G.start, FrontLimit K L e D q n → PositiveRear D n

private theorem positive_ae (hK : Body K) (hL : Body L)
    (sum : K = P + summand b) (diff : L = P - summand b)
    (ker : ∀ x, (e x).1 = 0 ↔ x ∈ directions (summand b))
    (hd : Body ((fun x => (e x).1) '' P))
    {B : Axes} {G : AngularPatch (surface (body hd))} {θ : ℝ≥0∞}
    (deficit : DeficitOn hd B G θ) (fail : ¬ DirectionTest K L b) {q : E} (hq : q ∈ summand b) :
    ∀ᵐ n ∂(surface (body hd)).restrict G.start,
      FrontLimit K L e ((fun x => (e x).1) '' P) q n → PositiveRear ((fun x => (e x).1) '' P) n := by
  obtain ⟨eq,_,unit,reg,_⟩ := deficit
  let D := (fun x => (e x).1) '' P
  have zero : surface (body hd) {y ∈ G.start | FrontLimit K L e D q y ∧ VanishingRatio D y} = 0 := by
    by_contra mass
    exact fail (direction_of_zero_set hK hL sum diff ker hd B G eq unit
      (fun y hy => ⟨(reg y hy).1,(reg y hy).2.1⟩) hq mass)
  rw [ae_iff,Measure.restrict_apply' G.compact.measurableSet]
  apply measure_mono_null _ zero
  intro n hn
  have good := (reg n (G.sub hn.2)).2.1
  have one := mem_sphere_zero_iff_norm.mp (unit (G.sub hn.2))
  refine ⟨hn.2,?_⟩
  by_contra bad
  apply hn.1
  intro lim p hp r hr left right a ha ratio
  have pos : 0 < a := ha.1.lt_of_ne (by
    rintro rfl
    exact bad ⟨lim,p,hp,r,hr,left,right,ratio⟩)
  exact ⟨pos,regular_rear hd one good hp hr left right pos ratio⟩

theorem direction_or_residual (hK : Body K) (hL : Body L)
    (sum : K = P + summand b) (diff : L = P - summand b)
    (k : IsCompact P) (cv : Convex ℝ P) (rank : Module.finrank ℝ (directions (summand b)) = 4)
    (asym : ¬ HasCentre ((directions (summand b)).mkQ '' K)) :
    DirectionTest K L b ∨ ResidualProjection K L P (summand b) := by
  by_cases test : DirectionTest K L b
  · exact .inl test
  have no : ¬ UnequalSides P (summand b) := fun s => test (s.direction hK hL sum diff)
  obtain ⟨e,he,hd,B,G,θ,deficit⟩ := patch_of_no_sides hK sum k cv rank asym no
  refine .inr ⟨no,e,he,hd,B,G,θ,deficit,?_⟩
  intro q hq
  obtain ⟨ka,la⟩ := moved_projection sum diff he hq
  exact ⟨ka,la,positive_ae hK hL sum diff he hd deficit test hq⟩

end Matheron.Contact.Facet
