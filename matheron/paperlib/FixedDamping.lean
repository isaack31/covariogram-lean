import OnePole
import FixedTest
import ColumnBounds

/-! A sufficient condition for the one-pole estimate using caps,
coordinates and either a real contact mean or a weighted section limit. -/
open Set MeasureTheory Filter Metric Matheron.Surface
open scoped Topology Pointwise
noncomputable section
namespace Matheron
open Liu Contact
local notation "X" => EuclideanSpace ℝ (Fin 6)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "V" => (X →L[ℝ] ℂ)
variable {K L : Set X}

/-- Size relative to the supporting exponential, including the small
complex displacement. -/
def Contact.edgeSize (K : Set X) (z : V) : ℝ :=
  ‖exponentialTransform K z‖ * Real.exp (-(sSup ((fun x => (z x).re) '' K)))

/-- Physical estimate when the rear chord vanishes or its exponential
weight tends to zero. The default tests the first alternative alone.
It is an estimate on the actual body transforms before assuming any zeros.
The small damping is fixed before the unbounded sequence of frequencies. -/
def Contact.LiftOne (K L : Set X) (z : ℕ → V) {D : Set Plane} (hD : Body D)
    (n : Plane) (s h : ℕ → ℝ) (escape : Prop := False) : Prop :=
  ∀ (k : ℕ → ℕ) (l : ℕ → ℝ) (P : CurvatureProfile), StrictMono k →
    (∀ j, 0 < l j ∧ ∃ r > (0:ℝ), r*l j = Real.exp (-(s (k j))) ∧
      (surface (body hD)).real (ball n r) ≤ l j ∧
      l j ≤ (surface (body hD)).real (closedBall n r)) →
    (∀ u > 0, Tendsto (fun j => rescaledChord D n (h (k j)) (l j) u) atTop (𝓝 (P.height u))) →
    ((∀ u > 0, Tendsto (fun j => rescaledChord D (-n) (h (k j)) (l j) u) atTop (𝓝 0)) ∨ escape) →
    ∃ (ζ : ℂ) (C : ℝ), 0 ≤ ζ.re ∧ 0 < ‖ζ‖ ∧ ‖ζ‖ ≤ 1 ∧ 0 < C ∧
      ∀ ε > (0:ℝ), ∃ᶠ ρ : ℝ in 𝓝[>] 0, ∃ᶠ j in atTop,
        ‖normalizedLaplace (rescaledChord D n (h (k j)) (l j)) (ζ+ρ)‖ ≤
          ε + C * (edgeSize K (z (k j)) + edgeSize L (-z (k j))) / (h (k j)*l j)

open Contact.Tangential
open scoped ComplexConjugate

namespace Contact

/-- The factor on the right is fixed by the Jacobian and by the origin
used in the chart. The two orientations may be selected index by index. -/
def Represents (A : SlabChart) (K : Set X) (v : V) (b : ℝ) : Prop :=
  ∃ (o : X) (s : ℝ), A.Coordinates K v o s ∧
    |s| * Real.exp (-(v o).re) ≤ b * Real.exp (-(sSup ((fun x => (v x).re) '' K)))

theorem Represents.bound {A : SlabChart} {v : V} {d : ℝ} (h : Represents A K v d)
    (k : IsCompact A.body) : ‖A.total‖ ≤ d * edgeSize K v := by
  obtain ⟨o,s,coord,bd⟩ := h
  rw [← coord.transform k,norm_mul,norm_mul,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp,Complex.neg_re]
  exact (mul_le_mul_of_nonneg_right bd (norm_nonneg _)).trans (le_of_eq (by unfold edgeSize; ring))

theorem edgeSize_bar (K : Set X) (v : V) : edgeSize K (bar v) = edgeSize K v := by
  have eq : exponentialTransform K (bar v) = conj (exponentialTransform K v) := by
    rw [exponentialTransform,exponentialTransform,← integral_conj]
    apply integral_congr_ae
    filter_upwards with x
    rw [← Complex.exp_conj]
    rfl
  rw [edgeSize,edgeSize,eq,RCLike.norm_conj]
  rfl

def SectionLift (K L : Set X) (z : ℕ → V) {D : Set Plane} (hD : Body D)
    (n : Plane) (s h : ℕ → ℝ) (escape : Prop := False) : Prop :=
  ∀ (k : ℕ → ℕ) (l : ℕ → ℝ) (P : CurvatureProfile), StrictMono k →
    (∀ j, 0 < l j ∧ ∃ r > (0:ℝ), r*l j = Real.exp (-(s (k j))) ∧
      (surface (body hD)).real (ball n r) ≤ l j ∧
      l j ≤ (surface (body hD)).real (closedBall n r)) →
    (∀ u > 0, Tendsto (fun j => rescaledChord D n (h (k j)) (l j) u) atTop (𝓝 (P.height u))) →
    ((∀ u > 0, Tendsto (fun j => rescaledChord D (-n) (h (k j)) (l j) u) atTop (𝓝 0)) ∨ escape) →
    ∃ (φ : ℕ → ℕ) (ζ m : ℂ) (C b : ℝ) (A : ℕ → SlabChart) (W a : ℕ → ℝ),
      StrictMono φ ∧ 0 ≤ ζ.re ∧ 0 < ‖ζ‖ ∧ ‖ζ‖ ≤ 1 ∧ 0 < C ∧
      (∀ᶠ j in atTop, let u := C / (h (k (φ j))*l (φ j))
        0 ≤ u ∧ (Represents ((A j).attenuate (a j)) K (z (k (φ j))) u ∨
          Represents ((A j).attenuate (a j)) L (bar (-z (k (φ j)))) u)) ∧
      (escape → Tendsto (fun j => a j*W j) atTop atTop) ∧
      ((∃ q M L₀, PoleSections A W a q M L₀ (fun j =>
          rescaledChord D (-n) (h (k (φ j))) (l (φ j)) b⁻¹) ∧
        SectionTrace A a P.height b ζ m) ∨
       (DepthChart A W a D n (fun j => h (k (φ j))) b ∧
        ColumnTrace A a D hD n (fun j => h (k (φ j))) (l ∘ φ) b ζ m))

/-- The extra damping is used only in the proof. Neither an
oscillatory comparison nor a uniform estimate in ρ is an input. -/
theorem SectionLift.lift {z : ℕ → V} {D : Set Plane} {hD : Body D}
    {n : Plane} {s h : ℕ → ℝ} {escape : Prop}
    (test : SectionLift K L z hD n s h escape)
    {U R c : ℝ} (pU : 0 < U) (pc : 0 < c) (unit : ‖n‖ = 1)
    (pair : ∃ T ≥ (1:ℝ), ∀ t > 0, t ≤ normalWidth D n-t →
      chordDiameter D (-n) t ≤ T * chordDiameter D n t)
    (large : Tendsto s atTop atTop) (good : ∀ᶠ j in atTop, GoodScale (surface (body hD)) U R n (s j) ∧
      0 < h j ∧ h j ≤ c*Real.exp (-(s j))) :
    LiftOne K L z hD n s h escape := by
  intro k l P mono scale plus minus
  obtain ⟨φ,ζ,m,C,b,A,W,a,mφ,re,nz,bd,pC,coords,esc,tr⟩ :=
    test k l P mono scale plus minus
  have meas (j : ℕ) : Measurable (rescaledChord D n (h (k (φ j))) (l (φ j))) :=
    ((chord_semicontinuous hD.compact n).measurable.comp
      (measurable_const.mul measurable_id)).div_const _
  obtain ⟨D₀,pD,up⟩ := balanced_growth hD pU pc
  let f (j : ℕ) := h (k (φ j))
  have env : ∀ᶠ j in atTop, ∀ u > (0:ℝ),
      rescaledChord D n (f j) (l (φ j)) u ∈ Icc 0 (chordEnvelope D₀ u) := by
    filter_upwards [(mono.comp mφ).tendsto_atTop.eventually good] with j hj u pu
    obtain ⟨pl,r,pr,id,lo,hi⟩ := scale (φ j)
    exact up unit hj.1 pr pl id lo hi hj.2.1 hj.2.2 u pu
  have grow : ∀ᶠ j in atTop, ∀ u > (0:ℝ),
      |rescaledChord D n (f j) (l (φ j)) u| ≤ D₀ * (1+u) := by
    filter_upwards [env] with j hj u pu
    have le := hj u pu
    rw [abs_of_nonneg le.1]
    refine le.2.trans (mul_le_mul_of_nonneg_left (max_le (by linarith) ?_) pD.le)
    rcases le_total u 1 with h|h
    · exact (Real.rpow_le_one pu.le h (by norm_num : (0:ℝ) ≤ 8/9)).trans (by linarith)
    exact (Real.rpow_le_self_of_one_le h (by norm_num : (8:ℝ)/9 ≤ 1)).trans (by linarith)
  obtain ⟨q,M,L₀,sl,ψ,mψ,trace⟩ :
      ∃ (q M L₀ : ℝ), PoleSections A W a q M L₀ (fun j =>
        rescaledChord D (-n) (f j) (l (φ j)) b⁻¹) ∧
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ SectionTrace (A ∘ ψ) (a ∘ ψ) P.height b ζ m := by
    rcases tr with ⟨q,M,L₀,sl,tr⟩ | ⟨raw,tr⟩
    · exact ⟨q,M,L₀,sl,id,strictMono_id,tr⟩
    have ph : ∀ᶠ j in atTop, 0 < f j :=
      (mono.comp mφ).tendsto_atTop.eventually (good.mono fun _ v => v.2.1)
    have hz : Tendsto f atTop (𝓝 0) := by
      have lim := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp large)).const_mul c
      rw [mul_zero] at lim
      exact (squeeze_zero' (good.mono fun _ v => v.2.1.le)
        (good.mono fun _ v => v.2.2) lim).comp (mono.comp mφ).tendsto_atTop
    obtain ⟨T,ht,cmp⟩ := pair
    obtain ⟨B,sl⟩ := raw.poles tr unit ph (fun j => (scale (φ j)).1) hz pD ht cmp
      (env.mono fun _ v u pu => (v u pu).2)
    exact ⟨_,B,_,sl,tr.sections (sl.valid.mono fun _ v => v.1.compact)
      ph (fun j => (scale (φ j)).1) hz grow
      (fun u pu => (plus u pu).comp mφ.tendsto_atTop)⟩
  have caps := sl.caps (minus.imp
    (fun small => (small b⁻¹ (inv_pos.mpr trace.scale)).comp mφ.tendsto_atTop) esc)
  obtain ⟨B,pB,compare⟩ := trace.compare (F := fun j =>
    rescaledChord D n (h (k (φ (ψ j)))) (l (φ (ψ j)))) (sl.comp mψ)
    ⟨D₀,pD.le,mψ.tendsto_atTop.eventually grow⟩ (fun j => meas (ψ j))
    (fun u pu => (plus u pu).comp (mφ.comp mψ).tendsto_atTop) re bd
  let d := b⁻¹
  have pd : 0 < d := inv_pos.mpr trace.scale
  refine ⟨ζ,B*C,re,nz,bd,mul_pos pB pC,fun ε pe => ?_⟩
  have shift : Tendsto (fun t => d*t) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have ht : Tendsto (fun t : ℝ => d*t) (𝓝 0) (𝓝 (d*0)) :=
        (continuous_const.mul continuous_id).tendsto _
      rw [mul_zero] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_pos pd ht
  apply Eventually.frequently
  filter_upwards [compare,shift.eventually (caps.remove (div_pos (half_pos pe) pB))]
    with ρ hρ err
  obtain ⟨b,hb,hρ⟩ := hρ
  apply (mφ.comp mψ).tendsto_atTop.frequently
  apply Eventually.frequently
  filter_upwards [mψ.tendsto_atTop.eventually coords,mψ.tendsto_atTop.eventually caps.valid,
    mψ.tendsto_atTop.eventually err,hρ.eventually (gt_mem_nhds (half_pos pe))]
    with i hj hv change₁ approx
  let j := ψ i
  let u := C / (h (k (φ j))*l (φ j))
  let T := (A j).attenuate (a j)
  let F := (A j).attenuate (a j+d*ρ)
  have bound : ‖T.total‖ ≤ u * (edgeSize K (z (k (φ j))) + edgeSize L (-z (k (φ j)))) := by
    have nonneg (K : Set X) (v : V) : 0 ≤ edgeSize K v := by unfold edgeSize; positivity
    rcases hj with ⟨p,hj|hj⟩
    · exact (hj.bound hv.1.compact).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (nonneg _ _)) p)
    have bound := hj.bound hv.1.compact
    rw [edgeSize_bar] at bound
    exact bound.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (nonneg _ _)) p)
  have e := (lt_div_iff₀ pB).mp ((norm_sub_norm_le F.total T.total).trans_lt change₁)
  have id : B*C*(edgeSize K (z (k (φ j))) + edgeSize L (-z (k (φ j)))) / (h (k (φ j))*l (φ j)) =
      B*(u*(edgeSize K (z (k (φ j))) + edgeSize L (-z (k (φ j))))) := by unfold u; ring
  dsimp only [Function.comp_apply]
  rw [id]
  change ‖normalizedLaplace _ _‖ - b * ‖F.total‖ < ε/2 at approx
  linarith only [e,approx,mul_le_mul_of_nonneg_left bound pB.le,
    mul_le_mul_of_nonneg_right hb (norm_nonneg F.total)]

end Contact
end Matheron
