import ChordTrace
import PhysicalColumn
import TraceLimit

/-! A geometric alternative to assuming the limit of the weighted
sections. The real column formula and one scalar contact average are
enough when the residual exponent tends to zero on the body. -/
open Set MeasureTheory Filter Matheron.Boundary
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
local notation "X₄" => EuclideanSpace ℝ (Fin 4)

open Tangential

variable {D : Set X₂} {n : X₂} {h l a W G : ℕ → ℝ} {M q C L b : ℝ} {m ζ : ℂ}
  {A : ℕ → SlabChart} {H : ℝ → ℝ}

theorem Tangential.PoleSections.comp (s : PoleSections A W a q C L G) {φ : ℕ → ℕ}
    (mono : StrictMono φ) : PoleSections (A ∘ φ) (W ∘ φ) (a ∘ φ) q C L (G ∘ φ) := by
  obtain ⟨B,pB,rear⟩ := s.rear
  exact ⟨s.power,s.size,s.tall.comp mono.tendsto_atTop,mono.tendsto_atTop.eventually s.valid,
    B,pB,mono.tendsto_atTop.eventually rear⟩

def VanishingExponent (A : ℕ → SlabChart) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ z ∈ (A j).body, ‖(A j).exponent z‖ < ε

theorem VanishingExponent.comp (small : VanishingExponent A) {φ : ℕ → ℕ}
    (mono : StrictMono φ) : VanishingExponent (A ∘ φ) :=
  fun ε p => mono.tendsto_atTop.eventually (small ε p)

theorem weighted_of_volume (small : VanishingExponent A)
    (k : ∀ᶠ j in atTop, IsCompact (A j).body)
    {r : ℝ} (lim : Tendsto (fun j => volume.real (section5 (A j).body r)) atTop (𝓝 M)) :
    Tendsto (fun j => (A j).weighted r) atTop (𝓝 (Complex.I * (M:ℂ))) := by
  let V (j : ℕ) := section5 (A j).body r
  let F (z : ℂ) := Complex.I * Complex.exp z - Complex.I
  have cont : Continuous F := by unfold F; fun_prop
  have approx : Tendsto (fun j => (A j).weighted r - Complex.I * (volume.real (V j):ℂ))
      atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε pe
    have d : 0 < |M|+1 := by positivity
    obtain ⟨δ,pδ,lt⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x := 0))
      (ε/(|M|+1)) (div_pos pe d)
    filter_upwards [k,small δ pδ,lim.eventually (gt_mem_nhds
      (lt_add_of_le_of_pos (le_abs_self M) zero_lt_one))] with j kj hj bound
    have kv : IsCompact (V j) := compact_section5 kj r
    have cc : Continuous (fun y : Five => complexWeight (A j).exponent (r,y)) := by
      unfold complexWeight
      fun_prop
    have diff : (A j).weighted r - Complex.I * (volume.real (V j):ℂ) =
        ∫ y in V j, F ((A j).exponent (r,y)) := by
      rw [show Complex.I * (volume.real (V j):ℂ) = ∫ _ in V j, Complex.I by
        rw [setIntegral_const,Complex.real_smul,mul_comm]]
      exact (integral_sub (cc.continuousOn.integrableOn_compact kv)
        (integrableOn_const kv.measure_lt_top.ne)).symm
    rw [dist_zero_right,diff]
    refine lt_of_le_of_lt (norm_setIntegral_le_of_norm_le_const kv.measure_lt_top
      (C := ε/(|M|+1)) ?_) ?_
    · intro y hy
      have l := lt (show dist ((A j).exponent (r,y)) 0 < δ by
        rw [dist_zero_right]; exact hj _ hy)
      simpa only [show F 0 = 0 by simp [F],dist_zero_right] using l.le
    exact (mul_lt_mul_of_pos_left bound (div_pos pe d)).trans_eq (div_mul_cancel₀ _ d.ne')
  have add := approx.add (((Complex.continuous_ofReal.tendsto _).comp lim).const_mul Complex.I)
  simpa only [V,Function.comp_apply,sub_add_cancel,zero_add] using add

/-- After scaling by the chord length, the unweighted five-dimensional
section is the integral of the original four-dimensional fibres along
the corresponding chord, up to a constant Jacobian. -/
def ColumnTrace (A : ℕ → SlabChart) (a : ℕ → ℝ) (D : Set X₂) (hd : Body D)
    (n : X₂) (h l : ℕ → ℝ) (b : ℝ) (ζ m : ℂ) : Prop :=
  0 < b ∧ Tendsto (fun j => (b:ℂ) * (a j + Complex.I)) atTop (𝓝 ζ) ∧
  VanishingExponent A ∧ ∃ (J : Set (X₂ × X₄)) (x : X₂) (F : ChordFrame n) (d : ℝ),
    IsCompact J ∧ Prod.fst '' J = D ∧ 0 < d ∧ 0 < fibreVolume J x ∧
    m = Complex.I * ↑(d * fibreVolume J x) ∧
    (∀ y ∈ D, ⟪n,y⟫ = hd.support 0 n → y = x) ∧
    Tendsto (tiltedMean D n (fibreVolume J)) atTop (𝓝 (fibreVolume J x)) ∧
    ∀ᶠ j in atTop, ∀ u > (0:ℝ),
      volume.real (section5 (A j).body (b*u)) = d * (F.column D (fibreVolume J) (h j*u) / l j) ∨
      d = 1 ∧ ∃ (τ : ℝ) (δ : ℝ → X₄), ∀ t v,
        (b*u,packFive (t,v)) ∈ (A j).body ↔
          (F.point D (h j*u) (τ+l j*t),v+δ t) ∈ J

theorem ColumnTrace.sections {hd : Body D} (s : ColumnTrace A a D hd n h l b ζ m)
    (k : ∀ᶠ j in atTop, IsCompact (A j).body)
    (ph : ∀ᶠ j in atTop, 0 < h j) (pl : ∀ j, 0 < l j) (zero : Tendsto h atTop (𝓝 0))
    {B : ℝ}
    (growth : ∀ᶠ j in atTop, ∀ u > (0:ℝ), |rescaledChord D n (h j) (l j) u| ≤ B*(1+u))
    (conv : ∀ u > 0, Tendsto (fun j => rescaledChord D n (h j) (l j) u) atTop (𝓝 (H u))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ SectionTrace (A ∘ φ) (a ∘ φ) H b ζ m := by
  obtain ⟨pb,freq,small,J,x,F,d,kJ,proj,pd,px,rfl,face,avg,id⟩ := s
  obtain ⟨φ,hφ,lim⟩ := F.volume_trace kJ hd proj face avg ph pl zero growth conv
  refine ⟨φ,hφ,pb,mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr
    (mul_pos pd px).ne'),freq.comp hφ.tendsto_atTop,?_⟩
  filter_upwards [lim,ae_restrict_mem measurableSet_Ioi] with u cu pu
  have real : Tendsto (fun j => volume.real (section5 (A (φ j)).body (b*u))) atTop
      (𝓝 (d*(fibreVolume J x * H u))) := by
    refine (cu.const_mul d).congr' ?_
    filter_upwards [hφ.tendsto_atTop.eventually id,hφ.tendsto_atTop.eventually k] with j hj kj
    rcases hj u pu with eq|⟨d1,τ,δ,eq⟩
    · exact eq.symm
    rw [d1,one_mul]
    exact (F.slice_volume kJ proj (compact_section5 kj _) _ τ δ (pl (φ j)) eq).symm
  have weighted := weighted_of_volume (small.comp hφ) (hφ.tendsto_atTop.eventually k) real
  simpa only [Complex.ofReal_mul,mul_assoc,Function.comp_apply] using weighted

end Matheron.Contact
