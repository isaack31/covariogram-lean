import LensBasic
import HorizontalBarycentre

open Set Filter MeasureTheory
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

variable {D S : Set Base} {r : Base → ℝ}

abbrev RealTest := Base →L[ℝ] ℝ

/-- Normalized real Laplace moments as in the planar rigidity statement. -/
def ratio (D : Set Base) (r : Base → ℝ) (j : ℕ) (l : RealTest) :=
  (∫ x in D, Real.exp (l x) * r x ^ j) / ∫ x in D, Real.exp (l x)

def RealParity (D : Set Base) (r : Base → ℝ) : Prop :=
  ∀ j ∈ ({1,2} : Set ℕ), ∀ l : RealTest, ratio D r j l = ratio D r j (-l)

theorem weight_pos (k : IsCompact D) (full : (interior D).Nonempty) (l : RealTest) :
    0 < ∫ x in D, Real.exp (l x) := by
  let : (volume : Measure Base).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ (fun x => (Real.exp_pos (l x)).le))
    (l.continuous.rexp.continuousOn.integrableOn_compact k)).mpr
  exact lt_of_lt_of_le (isOpen_interior.measure_pos volume full)
    (measure_mono (fun x hx => ⟨(Real.exp_pos (l x)).ne',interior_subset hx⟩))

def liftTest (l : RealTest) : Test := Complex.ofRealCLM.comp l

theorem line_uniqueness {F G : Test → ℂ}
    (a : AnalyticOnNhd ℂ F univ) (b : AnalyticOnNhd ℂ G univ)
    (same : ∀ l, F (liftTest l) = G (liftTest l)) (f : Test) : F f = G f := by
  let u := Complex.reCLM.comp f
  let w := Complex.imCLM.comp f
  let L (t : ℂ) : Test := liftTest u + t • liftTest w
  have real (t : ℝ) : L t = liftTest (u + t • w) := by
    apply ContinuousLinearMap.ext
    intro x
    simp [L,liftTest]
  have z : L Complex.I = f := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [L,liftTest,u,w,add_apply,ContinuousLinearMap.comp_apply,
      smul_apply,Complex.ofRealCLM_apply,Complex.reCLM_apply,
      Complex.imCLM_apply,smul_eq_mul]
    rw [mul_comm,Complex.re_add_im]
  have an (t) : AnalyticAt ℂ L t := by unfold L;fun_prop
  have m : AnalyticOnNhd ℂ (F ∘ L) univ :=
    fun t _ => (a (L t) (mem_univ _)).comp (an t)
  have n : AnalyticOnNhd ℂ (G ∘ L) univ :=
    fun t _ => (b (L t) (mem_univ _)).comp (an t)
  have t : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] ((0:ℝ):ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.tendsto 0).mono_left
      nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun e => hx (Complex.ofReal_injective e)
  have freq : ∃ᶠ y in 𝓝[≠] ((0:ℝ):ℂ), (F ∘ L) y = (G ∘ L) y := by
    apply t.frequently
    apply Eventually.frequently
    filter_upwards with y
    simp only [Function.comp_apply,real,same]
  have eq := m.eqOn_of_preconnected_of_frequently_eq n isPreconnected_univ (mem_univ _) freq
  simpa only [Function.comp_apply,z] using eq (mem_univ Complex.I)

/-- Only the first moment will be needed for contracted superlevels. -/
def FirstRatio (D : Set Base) (r : Base → ℝ) : Prop :=
  ∀ l : RealTest, ratio D r 1 l = ratio D r 1 (-l)

theorem TwoEven.firstRatio (h : TwoEven D r) (k : IsCompact D) (full : (interior D).Nonempty) :
    FirstRatio D r := by
  intro l
  apply (div_eq_div_iff (weight_pos k full l).ne' (weight_pos k full (-l)).ne').mpr
  simpa [tilt] using h.real 1 (by simp) l 1

theorem momentEven_of_ratio {j : ℕ} (h : ∀ l, ratio D r j l = ratio D r j (-l))
    (k : IsCompact D) (full : (interior D).Nonempty) (c : ContinuousOn r D) :
    MomentEven D r j := by
  intro f
  let U := horizontal D (fun x => (r x : ℂ)^j)
  let V := horizontal D (fun _ => 1)
  have a : AnalyticOnNhd ℂ U univ := entire_horizontal k
    ((show ContinuousOn (fun x => (r x : ℂ)^j) D by fun_prop).integrableOn_compact k)
  have b : AnalyticOnNhd ℂ V univ :=
    entire_horizontal k (integrableOn_const k.measure_lt_top.ne)
  refine line_uniqueness (F := fun u => U u * V (-u)) (G := fun u => U (-u) * V u) ?_ ?_ ?_ f
  rotate_left 2
  · intro l
    have e := (div_eq_div_iff (weight_pos k full l).ne' (weight_pos k full (-l)).ne').mp (h l)
    have q := congrArg Complex.ofReal e
    simpa [U,V,horizontal,liftTest,← integral_complex_ofReal,Complex.ofReal_exp] using q
  · intro x _
    exact (a x (mem_univ _)).mul ((b (-x) (mem_univ _)).comp
      (show AnalyticAt ℂ (fun u : Test => -u) x by fun_prop))
  · intro x _
    exact ((a (-x) (mem_univ _)).comp
      (show AnalyticAt ℂ (fun u : Test => -u) x by fun_prop)).mul (b x (mem_univ _))

theorem RealParity.twoEven (h : RealParity D r) (k : IsCompact D)
    (full : (interior D).Nonempty) (c : ContinuousOn r D) : TwoEven D r :=
  fun f j hj => momentEven_of_ratio (h j hj) k full c f

end Matheron.Fibre.Modes.Horizontal
