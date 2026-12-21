import VerticalWindows
import FrequencyHeight
import FixedTest
import TangentAxis
import VerticalZeros
import RealStrip

/-! A physical angular measure and a regular contact. Only positive
ratios require regularity at the opposite contact.
The remaining input concerns lifting the extracted planar chords to
the four physical transform limits. -/
open Set MeasureTheory Filter Metric Matheron.Surface
open scoped Topology Pointwise
noncomputable section
namespace Matheron
open Liu Contact
local notation "X" => EuclideanSpace ℝ (Fin 6)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "V" => (X →L[ℝ] ℂ)
variable {K L : Set X} {b : C(X,ℝ)}

/-- The chart is chosen on the surface measure of the planar body.
In the positive branch the same factor must vanish at every seed. -/
def Contact.ScaledAt (K L : Set X) (b : C(X,ℝ)) (v : ℕ → V) : Prop :=
  ∃ l r : X, l ∈ (directions (summand b))ᗮ ∧ r ∈ (directions (summand b))ᗮ ∧
    (∀ i ∈ horizontal b, ∃ s t : ℂ, i = s • Liu.axis l + t • Liu.axis r) ∧
    ∃ (D : Set Plane) (hD : Body D) (P : AngularPatch (surface (body hD))) (A R : ℝ)
      (S : Set Plane),
      max 131072 (Real.exp 1) ≤ A ∧ 2 ≤ R ∧ S ⊆ P.start ∧ surface (body hD) S ≠ 0 ∧
      ∀ y ∈ S, ‖y‖ = 1 ∧ ∃ (δ M a c : ℝ) (U : SideChart D y δ M) (W : SideChart D (-y) δ M),
        0 < δ ∧ U.chart.q = W.chart.q ∧ W.chart.e 0 = -U.chart.e 0 ∧
        RegularPole D U.chart.p y ∧ (0 < a → RegularPole D W.chart.p (-y)) ∧
        a ∈ Ico (0:ℝ) 1 ∧ SupportRatio D U.chart.p W.chart.p y a ∧ 0 < c ∧
        4*(1+513*c*Real.exp 1) < R*((1/8)*min (1/(512*A)) (c/Real.exp 1)) ∧
        ∀ (s t : ℕ → ℝ) (w δ : ℕ → ℂ),
        let z := fun j => v j + δ j • Liu.axis r + w j • Liu.axis (l + P.x y • r)
        Tendsto δ atTop (𝓝 0) → Tendsto (fun j => (w j).im) atTop atTop →
        (∀ j : ℕ, (j : ℝ) ≤ s j ∧ GoodScale (surface (body hD)) (512*A) R y (s j) ∧
          |t j - s j| ≤ 1 ∧ ‖w j‖ = Real.exp (t j)) →
        (∀ᶠ j in atTop, Real.exp (t j) ≤ 513*(w j).im) →
        if a = 0 then LiftOne K L z hD y s (fun j => c/(w j).im) ∨
          SectionLift K L z hD y s (fun j => c/(w j).im) ∨
          RealPole K L z D hD y (fun j => c/(w j).im)
        else FactoredZeros K L z →
          WindowLift K L z hD U W a (fun j => c/(w j).im) ∨
          LiftPair K L z U W a (fun j => c/(w j).im) ∨
            RealPole K L z D hD y (fun j => c/(w j).im) ∧
            (PhasedPole K L z D hD y (fun j => c/(w j).im) →
              LiftPair K L z U W a (fun j => c/(w j).im))

theorem Contact.ScaledAt.fixed {v : ℕ → V} (test : ScaledAt K L b v) : FixedAt K L b v := by
  obtain ⟨l,r,hl,hr,span,D,hD,P,A,R,S,hA,hR,sub,pos,check⟩ := test
  refine ⟨l,r,hl,hr,span,Plane,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,surface (body hD),inferInstance,P,A,R,S,hA,hR,sub,pos,?_⟩
  intro y hy s t w δ z ht hw band sector zeros
  have kills := zeros.common
  obtain ⟨unit,τ,M,a,c,U,W,pτ,shear,flip,ra,rb,ha,comp,pc,gap,lift⟩ := check y hy
  have large : Tendsto s atTop atTop :=
    tendsto_atTop_mono (fun j => (band j).1) tendsto_natCast_atTop_atTop
  have pA : 0 < A := (by norm_num : (0:ℝ) < 131072).trans_le ((le_max_left _ _).trans hA)
  let h j := c/(w j).im
  have good : ∀ᶠ j in atTop, GoodScale (surface (body hD)) (512*A) R y (s j) ∧
      c/Real.exp 1*Real.exp (-(s j)) ≤ h j ∧ h j ≤ 513*c*Real.exp 1*Real.exp (-(s j)) := by
    filter_upwards [sector] with j hj
    exact ⟨(band j).2.1,frequency_height pc (band j).2.2.1 (band j).2.2.2 hj⟩
  have act := lift s t w δ ht hw band sector
  split_ifs at act with az
  · rw [az] at comp
    have bound : LiftOne K L z hD y s h := by
      rcases act with direct | inputs
      · exact direct
      have sections := inputs.elim id fun p => p.sections unit
      apply sections.lift (by positivity : 0 < 512*A) (by positivity : 0 < 513*c*Real.exp 1)
        (R := R) unit (rear_chord hD unit pτ shear flip ra comp (by norm_num)) large
      filter_upwards [good] with j hj
      exact ⟨hj.1,lt_of_lt_of_le (by positivity) hj.2.1,hj.2.2⟩
    exact (one_pole_conflict (by positivity : 0 < 512*A) hR (div_pos pc (Real.exp_pos 1))
      (by positivity : 0 < 513*c*Real.exp 1) gap unit pτ shear flip ra
      large good (.inl comp) bound kills).elim
  have pa := lt_of_le_of_ne ha.1 (Ne.symm az)
  specialize rb pa
  have pairTest : LiftPair K L z U W a h := by
    rcases act zeros with charts | ready | ⟨raw,prove⟩
    · apply charts.lift pτ ra rb pa zeros
      intro e v w b ck cl small pos scale
      obtain ⟨H,bd⟩ := ck.strip cl (by positivity : 0 < 512*A) hR (div_pos pc (Real.exp_pos 1))
        (by positivity : 0 < 513*c*Real.exp 1) gap unit pτ shear flip ra comp ha.2 large good
        small pos scale
      exact phase_selection _ (B := H) (bd.mono fun j hj => hj (kills j).1 (kills j).2)
    · exact ready
    exact prove (raw.phases (by positivity : 0 < 512*A) hR (div_pos pc (Real.exp_pos 1))
      (by positivity : 0 < 513*c*Real.exp 1) gap unit pτ shear flip ra comp ha.2 large good kills)
  obtain ⟨γ,⟨pγ,le⟩,lifted⟩ := pairTest
  obtain ⟨φ,m,d,C,mono,pair,pC,env,bend,bound⟩ := paired_profile hD
    (by positivity : 0 < 512*A) hR (div_pos pc (Real.exp_pos 1))
    (by positivity : 0 < 513*c*Real.exp 1) gap unit (P.atom y (sub hy))
    pτ shear flip ra rb pa comp large good
  have lower : (1:ℝ) ≤ R := by linarith
  have pR : 0 < R := zero_lt_one.trans_le lower
  have pos : 0 < 1/R^9 := by positivity
  have up : 1/R^9 ≤ 1 := (div_le_one (by positivity : 0 < R^9)).mpr (one_le_pow₀ lower)
  have hu : (1/R^9)*γ ∈ Ioc (0:ℝ) 1 :=
    ⟨mul_pos pos pγ,(mul_le_of_le_one_right pos.le le).trans up⟩
  have bend' := d.rescale_bend pγ le pos bend
  have env' := d.rescale_envelope pγ le pC env
  have pc' : 0 < C/γ^((8:ℝ)/9) := by positivity
  have α : (8:ℝ)/9 ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have phase := (d.rescale pγ).closedPhase ((d.rescale pγ).graph_growth pc' α env') hu bend'
  refine ⟨d.rescale pγ,C/γ^((8:ℝ)/9),8/9,(1/R^9)*γ,a,pc',α,env',hu,bend',pa,ha.2,fun u => ?_⟩
  obtain ⟨j,ρ,N,F,mj,seed,data⟩ := lifted φ m _ mono (pair.rescale pγ) (bound γ pγ)
    ⟨_,hu,bend',phase⟩ u
  exact ⟨φ ∘ j,ρ,N,F,mono.comp mj,seed,data⟩

def Contact.ScaledTest (K L : Set X) (b : C(X,ℝ)) : Prop :=
  ∀ v : ℕ → V, Tendsto v atTop (𝓝 0) → (∀ j, bar (v j) = v j) →
    ∃ k : ℕ → ℕ, ScaledAt K L b (v ∘ k)

theorem Contact.ScaledTest.fixed (test : ScaledTest K L b) : FixedTest K L b := by
  intro v small real
  obtain ⟨k,t⟩ := test v small real
  exact ⟨k,t.fixed⟩

/-- With surface tests, both families of contact lines concern the
same selected factorization. The two remaining inputs are explicit. -/
theorem classification_six_of_scaled_tests (hK : Body K) (hL : Body L)
    (rays : covariogram K = covariogram L → ¬ Equivalent K L →
      ∀ a b, RemainingOverlap K L (summand a) (summand b) →
        Surface.SelectedRates hK hL a b →
          (ProfileTest K (-L) a ∨ ScaledTest K (-L) a) ∧ (ProfileTest K L b ∨ ScaledTest K L b))
    (geometry : covariogram K = covariogram L → ¬ Equivalent K L →
      ∀ (a b : C(X,ℝ)) (f g : V → ℂ) (k : ℕ → ℕ),
      RemainingOverlap K L (summand a) (summand b) → Surface.SelectedRates hK hL a b →
      Factorization K L f g → StrictMono k → AxisGrowth f k a → AxisGrowth g k b →
      ExpandedAtAllCenters f a (summand b) → ExpandedAtAllCenters g b (summand a) →
      Boundary.ContactLines hK (summand a) (summand b) →
      Boundary.ContactLines hK (summand b) (summand a) → Splits (K-K)) :
    (covariogram K = covariogram L ∧ ¬ Equivalent K L) ↔ SixProducts K L := by
  refine classification_six_of_contact_lines hK hL ?_ geometry
  intro eq bad a b rem sel
  obtain ⟨left,right⟩ := rays eq bad a b rem sel
  exact ⟨left.imp_right ScaledTest.fixed,right.imp_right ScaledTest.fixed⟩

/-- Prescribe the real centres in advance. The successful index is
chosen by the angular argument. No convergence of the centres is needed. -/
def Contact.RealCentres (K L : Set X) (b : C(X,ℝ)) : Prop :=
  ∃ y : ℕ → X, (∀ j, ∀ x ∈ K, ‖Liu.axis (y j) x‖ ≤ 1/8) ∧
    FixedAt K L b (fun j => Liu.axis (y j))

theorem Contact.RealCentres.expansion {h f g : V → ℂ} {k : ℕ → ℕ} {p : X}
    (test : RealCentres K L b)
    (hK : Body K) (hL : Body L) (fact : Factorization K L f g)
    (div : TransformDivisor K h) (herm : ∀ z, h (bar z) = star (h z))
    (ht : FiniteType h) (an : AnalyticOnNhd ℂ h univ)
    (share : ∀ z, h z = 0 → g z = 0) (sb : ShiftBound h)
    (hk : StrictMono k) (growth : CenteredGrowth h k b) (hp : p ∈ summand b) :
    UniformExpansion (recentered h p) (horizontal b) := by
  obtain ⟨y,sm,patch⟩ := test
  obtain ⟨l,r,hl,hr,span,j,clear⟩ := patch.clear hK hL fact div herm share
    (fun _ => by ext1 x; simp [bar_apply,Liu.axis]) sm
  have live : h (Liu.axis (y j)) ≠ 0 := by
    obtain ⟨A,ax,_⟩ := sb
    rw [ax,Ne,Complex.ofReal_eq_zero]
    exact (Real.exp_pos _).ne'
  have both (t : ℝ) : ∃ n, Along (recentered h p) (Liu.axis (l + t • r)) n := by
    have fin := ht.finite_on_chart an live clear (t:ℂ)
    rw [axis_scale,← map_add] at fin
    refine factor_along_translate fin hK (Submodule.add_mem _ hl (Submodule.smul_mem _ t hr))
      hp ht an herm sb hk growth ?_
    intro z hz
    obtain ⟨_,_,eq⟩ := div
    rw [eq,hz,zero_mul]
  obtain ⟨_,a⟩ := both 0
  obtain ⟨_,c⟩ := both 1
  simp only [zero_smul,add_zero] at a
  simp only [one_smul,map_add] at c
  apply expansion_of_two (analytic_recentered an p) a c
  intro i hi
  obtain ⟨s,t,rfl⟩ := span i hi
  exact ⟨s-t,t,by ext1 x; simp only [add_apply,smul_apply,smul_eq_mul]; ring⟩

/-- The two horizontal directions can use different tests. -/
def Contact.DirectionTest (K L : Set X) (b : C(X,ℝ)) : Prop :=
  ProfileTest K L b ∨ RealCentres K L b ∨ TangentAxis K L b

theorem Contact.FixedAt.direction (test : FixedAt K L b (fun _ => 0)) : DirectionTest K L b :=
  .inr (.inl ⟨fun _ => 0,fun _ _ _ => by simp,by simpa only [map_zero] using test⟩)

theorem Contact.ScaledAt.direction (test : ScaledAt K L b (fun _ => 0)) : DirectionTest K L b :=
  test.fixed.direction

theorem Contact.ScaledTest.direction (test : ScaledTest K L b) : DirectionTest K L b := by
  obtain ⟨_,h⟩ := test (fun _ => 0) tendsto_const_nhds (fun _ => by ext1 x; simp [bar_apply])
  exact ScaledAt.direction h

private theorem expand_selected {h f g : V → ℂ} {Q : Set X} {k : ℕ → ℕ}
    (test : DirectionTest K L b) (hK : Body K) (hL : Body L) (fact : Factorization K L f g)
    (div : TransformDivisor K h) (herm : ∀ z, h (bar z) = star (h z))
    (ht : FiniteType h) (an : AnalyticOnNhd ℂ h univ)
    (share : ∀ z, h z = 0 → g z = 0) (sb : ShiftBound h)
    (hk : StrictMono k) (growth : CenteredGrowth h k b)
    (sum : K = Q + summand b) (c : IsCompact (summand b)) (v : Convex ℝ (summand b))
    (alt : (BandEscape h b ∧ HighRays h b) ∨ ExpandedAtAllCenters h b Q) :
    ExpandedAtAllCenters h b Q := by
  have finish (expand : ∀ p ∈ summand b, UniformExpansion (recentered h p) (horizontal b)) :
      ExpandedAtAllCenters h b Q := by
    intro p hp
    have ex := expand p hp
    exact ⟨ex,fun a => (div.recenter p).at_contacts hK (analytic_recentered an p)
      (ht.recenter p) ex (a.contacts hK sum c v)⟩
  rcases test with profile | fixed | two
  · exact alt.resolve_left (profile.excludes hK hL fact div herm share)
  · exact finish fun _ hp => fixed.expansion hK hL fact div herm ht an share sb hk growth hp
  exact finish fun _ hp => two.expansion hK hL fact div herm ht an share sb hk growth hp

/-- The outstanding geometric argument only has to treat families
with central generic sections on both sides, in every adapted frame.
The two inputs for arbitrary pairs remain explicit. -/
theorem classification_six_of_central_contacts (hK : Body K) (hL : Body L)
    (rays : covariogram K = covariogram L → ¬ Equivalent K L →
      ∀ a b, RemainingOverlap K L (summand a) (summand b) →
        Surface.SelectedRates hK hL a b →
          DirectionTest K (-L) a ∧ DirectionTest K L b)
    (geometry : covariogram K = covariogram L → ¬ Equivalent K L →
      ∀ (a b : C(X,ℝ)) (f g : V → ℂ) (k : ℕ → ℕ),
      RemainingOverlap K L (summand a) (summand b) → Surface.SelectedRates hK hL a b →
      Factorization K L f g → StrictMono k → AxisGrowth f k a → AxisGrowth g k b →
      ExpandedAtAllCenters f a (summand b) → ExpandedAtAllCenters g b (summand a) →
      Boundary.ContactLines hK (summand a) (summand b) →
      Boundary.ContactLines hK (summand b) (summand a) →
      Boundary.CentralSections (summand a) (summand b) →
      Boundary.CentralSections (summand b) (summand a) → Splits (K-K)) :
    (covariogram K = covariogram L ∧ ¬ Equivalent K L) ↔ SixProducts K L := by
  refine ⟨?_,SixProducts.ambiguity⟩
  rintro ⟨eq,bad⟩
  by_contra fail
  obtain ⟨a,b,f,g,k,rem,sel,F,hk,x,y,hx,hy,pa,pb⟩ := six_obstruction hK hL eq bad fail
  obtain ⟨left,right⟩ := rays eq bad a b rem sel
  obtain ⟨sf,sg⟩ := F.shift_bounds hK hL
  have split := rem.prior.plane.1
  have ef := expand_selected left hK (reflected_body hL) (F.exchange hL)
    ⟨g,F.analyticB,F.left⟩ F.hermitianA F.typeA F.analyticA (fun z hz => by rw [hz,zero_mul])
    sf hk hx (split.sum.trans (add_comm _ _)) split.left.1 split.left.2.1 pa
  have eg := expand_selected right hK hL F
    ⟨f,F.analyticA,fun v => (F.left v).trans (mul_comm _ _)⟩ F.hermitianB F.typeB F.analyticB
    (fun _ hz => hz) sg hk hy split.sum split.right.1 split.right.2.1 pb
  obtain ⟨ab,ba⟩ := Boundary.selected_contact_lines hK hL rem sel F hk x y ef eg
  obtain ⟨ca,cb⟩ := Boundary.selected_centres hK hL rem F
  exact rem.prior.common (geometry eq bad a b f g k rem sel F hk x y ef eg ab ba (ca ef) (cb eg))

end Matheron
