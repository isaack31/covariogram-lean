import RayTests
import FixedCentre
import SelectedSweeps

/-! A pointwise test for a projection with a singular angular measure.
The real tilt may be held fixed by choosing a constant index, or it may
tend to zero. A single direction is used along the entire sequence. -/
open Set MeasureTheory Filter Metric
open scoped Topology Pointwise
noncomputable section
namespace Matheron
open Liu Contact
local notation "X" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (X →L[ℝ] ℂ)
variable {K L : Set X} {f g : V → ℂ} {b : C(X,ℝ)}

/-- The oriented sequence consists of zeros of one and the same factor. -/
def Contact.FactoredZeros (K L : Set X) (z : ℕ → V) : Prop :=
  ∃ f g, Factorization K L f g ∧ ∀ j, g (z j) = 0

theorem Contact.FactoredZeros.common {z : ℕ → V} (zeros : FactoredZeros K L z) :
    ∀ j, exponentialTransform K (z j) = 0 ∧ exponentialTransform L (-z j) = 0 := by
  obtain ⟨f,g,fact,zero⟩ := zeros
  intro j
  simp [fact.left,fact.right,zero]

/-- The chosen family of tilts and the patch are fixed before the centre.
The profile construction only has to work on a subset of positive mass. -/
def Contact.FixedAt (K L : Set X) (b : C(X,ℝ)) (u : ℕ → V) : Prop :=
  ∃ l r : X, l ∈ (directions (summand b))ᗮ ∧ r ∈ (directions (summand b))ᗮ ∧
    (∀ i ∈ horizontal b, ∃ s t : ℂ, i = s • Liu.axis l + t • Liu.axis r) ∧
    ∃ (D : Type) (_ : NormedAddCommGroup D) (_ : NormedSpace ℝ D) (_ : FiniteDimensional ℝ D)
      (_ : MeasurableSpace D) (_ : BorelSpace D) (μ : Measure D) (_ : IsFiniteMeasure μ)
      (P : AngularPatch μ) (A R : ℝ) (S : Set D),
      max 131072 (Real.exp 1) ≤ A ∧ 2 ≤ R ∧ S ⊆ P.start ∧ μ S ≠ 0 ∧
      ∀ y ∈ S, ∀ (s t : ℕ → ℝ) (w δ : ℕ → ℂ),
        let z := fun j => u j + δ j • Liu.axis r + w j • Liu.axis (l + P.x y • r)
        Tendsto δ atTop (𝓝 0) → Tendsto (fun j => (w j).im) atTop atTop →
        (∀ j : ℕ, (j : ℝ) ≤ s j ∧ GoodScale μ (512*A) R y (s j) ∧
          |t j - s j| ≤ 1 ∧ ‖w j‖ = Real.exp (t j)) →
        (∀ᶠ j in atTop, Real.exp (t j) ≤ 513*(w j).im) →
        FactoredZeros K L z → AlignedProfile K L z

theorem Contact.FixedAt.clear {h : V → ℂ} {u : ℕ → V} (test : FixedAt K L b u)
    (hK : Body K) (hL : Body L) (fact : Factorization K L f g)
    (div : TransformDivisor K h) (herm : ∀ z, h (bar z) = star (h z))
    (share : ∀ z, h z = 0 → g z = 0)
    (real : ∀ j, bar (u j) = u j) (sm : ∀ j, ∀ x ∈ K, ‖u j x‖ ≤ 1/8) :
    ∃ l r : X, l ∈ (directions (summand b))ᗮ ∧ r ∈ (directions (summand b))ᗮ ∧
      (∀ i ∈ horizontal b, ∃ s t : ℂ, i = s • Liu.axis l + t • Liu.axis r) ∧
      ∃ j, ClearPatch h (u j) (Liu.axis l) (Liu.axis r) := by
  obtain ⟨l,r,hl,hr,span,D,m,a,o,p,bor,μ,fin,P,A,R,S,ha,hR,sub,pos,check⟩ := test
  refine ⟨l,r,hl,hr,span,?_⟩
  by_contra! never
  have ae := fixed_centre_zeros P (u := u) never ha hR
  obtain ⟨y,hy,s,t,w,δ,small,large,hit⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pos
    (ae.filter_mono (ae_mono (Measure.restrict_mono_set μ sub)))
  let x := l + P.x y • r
  have hz (j : ℕ) : h (u j + δ j • Liu.axis r + w j • Liu.axis x) = 0 := by
    unfold x
    rw [add_comm,← add_assoc,map_add,← axis_scale]
    exact (hit j).2.2.2.2
  obtain ⟨w',d,hd,rise,hits,bd⟩ := orient_zeros hK div herm (u := fun _ => x) (v := u)
    real (.of_forall sm) small large hz
  let z (j) := u j + d j • Liu.axis r + w' j • Liu.axis x
  have zero (j) : g (z j) = 0 := share _ (hits j).2
  have rad (j) := mem_sphere_zero_iff_norm.mp (hit j).2.2.2.1
  refine AlignedProfile.excludes (z := z) ?_ hK hL fact zero
  refine check y hy s t w' d hd rise (fun j => ?_) ?_ ?_
  · exact ⟨(hit j).1,(hit j).2.1,(hit j).2.2.1,(hits j).1.trans (rad j)⟩
  · filter_upwards [bd] with j hj
    exact (rad j).symm.le.trans hj
  · exact ⟨f,g,fact,zero⟩

def Contact.FixedTest (K L : Set X) (b : C(X,ℝ)) : Prop :=
  ∀ v : ℕ → V, Tendsto v atTop (𝓝 0) → (∀ j, bar (v j) = v j) →
    ∃ k : ℕ → ℕ, FixedAt K L b (v ∘ k)

theorem Contact.FixedTest.bands {h : V → ℂ} (test : FixedTest K L b)
    (hK : Body K) (hL : Body L) (fact : Factorization K L f g)
    (div : TransformDivisor K h) (herm : ∀ z, h (bar z) = star (h z))
    (share : ∀ z, h z = 0 → g z = 0) : LocalBands h b := by
  by_contra fail
  obtain ⟨v,hv,real,_,never⟩ := shifts_of_not_localBands fail
  obtain ⟨n,sm⟩ := eventually_atTop.1 (hv.eventually (small_tilt hK))
  have tail : Tendsto (fun j : ℕ => j+n) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_right j n) tendsto_id
  obtain ⟨k,atK⟩ := test (fun j => v (j+n)) (hv.comp tail) (fun j => real _)
  obtain ⟨l,r,hl,hr,span,j,clear⟩ := atK.clear hK hL fact div herm share
    (fun j => real (k j+n)) (fun j => sm (k j+n) (Nat.le_add_left _ _))
  have dirs (t : ℝ) : ∃ x ∈ (directions (summand b))ᗮ,
      Liu.axis l + (t : ℂ) • Liu.axis r = Liu.axis x :=
    ⟨l + t • r,Submodule.add_mem _ hl (Submodule.smul_mem _ t hr),by rw [axis_scale,map_add]⟩
  exact never (k j+n) _ _ span dirs clear

theorem Contact.profile_or_fixed {h : V → ℂ} (test : ProfileTest K L b ∨ FixedTest K L b)
    (hK : Body K) (hL : Body L) (fact : Factorization K L f g)
    (div : TransformDivisor K h) (herm : ∀ z, h (bar z) = star (h z))
    (ht : FiniteType h) (an : AnalyticOnNhd ℂ h univ)
    (share : ∀ z, h z = 0 → g z = 0) : ¬ (BandEscape h b ∧ HighRays h b) := by
  rcases test with test|test
  · exact test.excludes hK hL fact div herm share
  exact fun hits => (bandEscape_iff ht an (div.unit hK)).mp hits.1
    (test.bands hK hL fact div herm share)

/-- Both terms of the geometric hypothesis refer to the very summands of
the selected factorization. The reflected partner is used for the left factor. -/
theorem classification_six_of_contact_lines (hK : Body K) (hL : Body L)
    (rays : covariogram K = covariogram L → ¬ Equivalent K L →
      ∀ a b, RemainingOverlap K L (summand a) (summand b) →
        Surface.SelectedRates hK hL a b →
          (ProfileTest K (-L) a ∨ FixedTest K (-L) a) ∧ (ProfileTest K L b ∨ FixedTest K L b))
    (geometry : covariogram K = covariogram L → ¬ Equivalent K L →
      ∀ (a b : C(X,ℝ)) (f g : V → ℂ) (k : ℕ → ℕ),
      RemainingOverlap K L (summand a) (summand b) → Surface.SelectedRates hK hL a b →
      Factorization K L f g → StrictMono k → AxisGrowth f k a → AxisGrowth g k b →
      ExpandedAtAllCenters f a (summand b) → ExpandedAtAllCenters g b (summand a) →
      Boundary.ContactLines hK (summand a) (summand b) →
      Boundary.ContactLines hK (summand b) (summand a) → Splits (K-K)) :
    (covariogram K = covariogram L ∧ ¬ Equivalent K L) ↔ SixProducts K L := by
  refine ⟨?_,SixProducts.ambiguity⟩
  rintro ⟨eq,bad⟩
  by_contra fail
  obtain ⟨a,b,f,g,k,rem,sel,F,hk,x,y,_,_,pa,pb⟩ := six_obstruction hK hL eq bad fail
  obtain ⟨left,right⟩ := rays eq bad a b rem sel
  have pf := pa.resolve_left (profile_or_fixed left hK (reflected_body hL) (F.exchange hL)
    ⟨g,F.analyticB,F.left⟩ F.hermitianA F.typeA F.analyticA (fun z hz => by rw [hz,zero_mul]))
  have pg := pb.resolve_left (profile_or_fixed right hK hL F
    ⟨f,F.analyticA,fun v => (F.left v).trans (mul_comm _ _)⟩ F.hermitianB F.typeB F.analyticB (fun _ hz => hz))
  obtain ⟨ab,ba⟩ := Boundary.selected_contact_lines hK hL rem sel F hk x y pf pg
  exact rem.prior.common (geometry eq bad a b f g k rem sel F hk x y pf pg ab ba)

theorem classification_six_of_fixed_tests (hK : Body K) (hL : Body L)
    (rays : covariogram K = covariogram L → ¬ Equivalent K L →
      ∀ a b, RemainingOverlap K L (summand a) (summand b) →
        Surface.SelectedRates hK hL a b →
          (ProfileTest K (-L) a ∨ FixedTest K (-L) a) ∧ (ProfileTest K L b ∨ FixedTest K L b))
    (geometry : covariogram K = covariogram L → ¬ Equivalent K L →
      ∀ (a b : C(X,ℝ)) (f g : V → ℂ) (k : ℕ → ℕ),
      RemainingOverlap K L (summand a) (summand b) → Surface.SelectedRates hK hL a b →
      Factorization K L f g → StrictMono k → AxisGrowth f k a → AxisGrowth g k b →
      ExpandedAtAllCenters f a (summand b) → ExpandedAtAllCenters g b (summand a) →
      Boundary.NoTransverse hK (summand a) (summand b) →
      Boundary.NoTransverse hK (summand b) (summand a) → Splits (K-K)) :
    (covariogram K = covariogram L ∧ ¬ Equivalent K L) ↔ SixProducts K L := by
  apply classification_six_of_contact_lines hK hL rays
  intro eq bad a b f g k rem sel F hk x y pf pg ab ba
  obtain ⟨split,da,db,dim,_⟩ := rem.prior.plane
  exact geometry eq bad a b f g k rem sel F hk x y pf pg
    (ab.noTransverse split.sum split.left.1 split.left.2.1 db dim)
    (ba.noTransverse (split.sum.trans (add_comm _ _)) split.right.1 split.right.2.1 da
      (by rw [Boundary.commonPlane,inf_comm]; exact dim))

end Matheron
