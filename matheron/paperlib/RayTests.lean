import AlignedSweep
import FactorExchange
import SixObstruction

/-! A sufficient test stated on the two body transforms. Both the
fixed-direction and the moving-direction test concern simultaneous zeros.
Neither test is assumed to hold for arbitrary projections. -/
open Set MeasureTheory Filter
open scoped Topology Pointwise
noncomputable section
namespace Matheron
open Liu Contact
local notation "X" => EuclideanSpace ℝ (Fin 6)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "V" => (X →L[ℝ] ℂ)
variable {K L : Set X} {f g : V → ℂ} {b : C(X,ℝ)}

/-- The profile and ratio are chosen before the testing segment.
A further subsequence and its two charts may depend on the segment. -/
def Contact.AlignedProfile (K L : Set X) (z : ℕ → V) : Prop :=
  ∃ (d : ChordSides) (C α u a : ℝ), 0 < C ∧ α ∈ Ioo (0:ℝ) 1 ∧
    (∀ s > 0, d.left s + d.right s ≤ C * max 1 (s ^ α)) ∧
    u ∈ Ioc (0:ℝ) 1 ∧ u*(d.left 1+d.right 1) < d.left u+d.right u ∧
    0 < a ∧ a < 1 ∧ ∀ t : ℝ, ∃ (k : ℕ → ℕ) (ρ : ℂ) (N : NormalSweep K Y ρ) (F : CapFrame X),
      StrictMono k ∧ (∀ j, F.seed j = z (k j)) ∧ AlignedData F N L d a t

theorem Contact.AlignedProfile.excludes {z : ℕ → V} (data : AlignedProfile K L z)
    (hK : Body K) (hL : Body L) (fact : Factorization K L f g) : ¬ ∀ i, g (z i) = 0 := by
  obtain ⟨d,C,α,u,a,pc,hα,env,hu,bend,ha,hlt,profile⟩ := data
  obtain ⟨t,test⟩ := d.aligned_sweep («X» := X) pc hα env hu bend ha hlt
  obtain ⟨k,ρ,N,F,_,seed,charts⟩ := profile t
  obtain ⟨j,hj⟩ := (test hK hL fact charts).exists
  exact fun zero => hj (by rw [seed,zero])

/-- The factorization is absent from the premise about the zeros. Only
the two actual transforms on a sequence of positive frequencies occur. -/
def Contact.RayTest (K L : Set X) (b : C(X,ℝ)) : Prop :=
  ∀ B : OrthonormalBasis (Fin 2) ℝ (directions (summand b))ᗮ,
  ∀ᶠ v in 𝓝 (0 : V), bar v = v →
    ∃ S : Set ℝ, ¬ S.Countable ∧ ∀ t ∈ S, ∀ n : X, ‖n‖ = 1 →
      (∃ c > (0:ℝ), n = c • ((B 0 : X) + t • (B 1 : X))) →
      ∀ w : ℕ → ℂ, Tendsto (fun i => (w i).im) atTop atTop →
      (∀ i, |(w i).re| ≤ 512*(w i).im) →
      (∀ i, exponentialTransform K (v + w i • Liu.axis n) = 0 ∧
        exponentialTransform L (-(v + w i • Liu.axis n)) = 0) →
      AlignedProfile K L (fun i => v + w i • Liu.axis n)

theorem Contact.RayTest.excludes {h : V → ℂ} (test : RayTest K L b)
    (hK : Body K) (hL : Body L) (fact : Factorization K L f g)
    (share : ∀ z, h z = 0 → g z = 0) : ¬ HighRays h b := by
  rintro ⟨B,v,S,lim,real,few,rays⟩
  obtain ⟨j,ok⟩ := (lim.eventually (test B)).exists
  obtain ⟨U,many,check⟩ := ok (real j)
  obtain ⟨t,ht,out⟩ := Set.not_subset.mp (show ¬ U ⊆ S from fun sub => many (few.mono sub))
  obtain ⟨n,hn,_,dir,hit⟩ := rays t out
  obtain ⟨w,rise,hits⟩ := hit j
  have zero (i) := share _ (hits i).2
  obtain ⟨H,_,_,_⟩ := extract_path K (fun _ => v j) (fun _ => n) w (fun _ => hn.ge) rise zero
  have data := check t ht n hn dir (w ∘ H.index) (rise.comp H.strict.tendsto_atTop)
    (fun i => (hits (H.index i)).1) (H.common fact)
  exact data.excludes hK hL fact H.zeros

/-- The good-scale version permits the centre of the angular window
and the real tilt to vary. It suffices to find one patch. -/
def Contact.PatchTest (K L : Set X) (b : C(X,ℝ)) : Prop :=
  ∃ (l r : X), l ∈ (directions (summand b))ᗮ ∧ r ∈ (directions (summand b))ᗮ ∧
    (∀ i ∈ horizontal b, ∃ s t : ℂ, i = s • Liu.axis l + t • Liu.axis r) ∧
    ∃ (D : Type) (_ : MetricSpace D) (_ : MeasurableSpace D) (_ : BorelSpace D)
      (μ : Measure D) (_ : IsFiniteMeasure μ) (P : AngularPatch μ) (A R : ℝ),
      max 131072 (Real.exp 1) ≤ A ∧ 2 ≤ R ∧
      ∀ (v : ℕ → V) (y : ℕ → D) (s t : ℕ → ℝ) (w δ : ℕ → ℂ),
        let z := fun j => v j + δ j • Liu.axis r + w j • Liu.axis (l + P.x (y j) • r)
        Tendsto v atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
        Tendsto (fun j => (w j).im) atTop atTop →
        (∀ j, bar (v j) = v j ∧ y j ∈ P.F ∧ (j : ℝ) ≤ s j ∧ GoodScale μ A R (y j) (s j) ∧
          |t j - s j| ≤ 1 ∧ ‖w j‖ = Real.exp (t j)) →
        (∀ᶠ j in atTop, Real.exp (t j) ≤ 513*(w j).im) →
        (∀ j, exponentialTransform K (z j) = 0 ∧ exponentialTransform L (-z j) = 0) →
        AlignedProfile K L z

theorem Contact.PatchTest.excludes {h : V → ℂ} (test : PatchTest K L b)
    (hK : Body K) (hL : Body L) (fact : Factorization K L f g)
    (div : TransformDivisor K h) (herm : ∀ z, h (bar z) = star (h z))
    (share : ∀ z, h z = 0 → g z = 0) : ¬ BandEscape h b := by
  rintro fail
  obtain ⟨l,r,hl,hr,span,D,m,o,bor,μ,fin,P,A,R,ha,hR,check⟩ := test
  obtain ⟨v,y,s,t,w,δ,hv,small,rise,hits,bd⟩ :=
    fail.positive_on_patch hK div herm span hl hr P ha hR
  let z := fun j => v j + δ j • Liu.axis r + w j • Liu.axis (l + P.x (y j) • r)
  have zero (j) : g (z j) = 0 := share _ (hits j).2.2.2.2.2.2
  have data := check v y s t w δ hv small rise (fun j => by
    obtain ⟨a,b,c,d,e,f,_⟩ := hits j
    exact ⟨a,b,c,d,e,f⟩) bd (fun j => by
      change exponentialTransform K (z j) = 0 ∧ exponentialTransform L (-z j) = 0
      simp [fact.left,fact.right,zero])
  exact data.excludes hK hL fact zero

def Contact.ProfileTest (K L : Set X) (b : C(X,ℝ)) := RayTest K L b ∨ PatchTest K L b

theorem Contact.ProfileTest.excludes {h : V → ℂ} (test : ProfileTest K L b)
    (hK : Body K) (hL : Body L) (fact : Factorization K L f g)
    (div : TransformDivisor K h) (herm : ∀ z, h (bar z) = star (h z))
    (share : ∀ z, h z = 0 → g z = 0) : ¬ (BandEscape h b ∧ HighRays h b) :=
  fun hits => test.elim (fun t => t.excludes hK hL fact share hits.2)
    (fun t => t.excludes hK hL fact div herm share hits.1)

/-- Both terms of the geometric hypothesis refer to the very summands of
the selected factorization. The reflected partner is used for the left factor. -/
theorem classification_six_of_profile_tests (hK : Body K) (hL : Body L)
    (rays : covariogram K = covariogram L → ¬ Equivalent K L →
      ∀ a b, RemainingOverlap K L (summand a) (summand b) →
        Surface.SelectedRates hK hL a b → ProfileTest K (-L) a ∧ ProfileTest K L b)
    (geometry : covariogram K = covariogram L → ¬ Equivalent K L →
      ∀ (a b : C(X,ℝ)) (f g : V → ℂ) (k : ℕ → ℕ),
      RemainingOverlap K L (summand a) (summand b) → Surface.SelectedRates hK hL a b →
      Factorization K L f g → StrictMono k → AxisGrowth f k a → AxisGrowth g k b →
      ExpandedAtAllCenters f a (summand b) → ExpandedAtAllCenters g b (summand a) →
      Splits (K-K)) :
    (covariogram K = covariogram L ∧ ¬ Equivalent K L) ↔ SixProducts K L := by
  refine ⟨?_,SixProducts.ambiguity⟩
  rintro ⟨eq,bad⟩
  by_contra fail
  obtain ⟨a,b,f,g,k,rem,sel,F,hk,x,y,_,_,pa,pb⟩ := six_obstruction hK hL eq bad fail
  obtain ⟨left,right⟩ := rays eq bad a b rem sel
  have pf := pa.resolve_left (left.excludes hK (reflected_body hL) (F.exchange hL)
    ⟨g,F.analyticB,F.left⟩ F.hermitianA (fun z hz => by rw [hz,zero_mul]))
  have pg := pb.resolve_left (right.excludes hK hL F
    ⟨f,F.analyticA,fun v => (F.left v).trans (mul_comm _ _)⟩ F.hermitianB (fun _ hz => hz))
  exact rem.prior.common (geometry eq bad a b f g k rem sel F hk x y pf pg)

end Matheron
