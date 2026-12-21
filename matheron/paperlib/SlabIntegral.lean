import ExponentialWeights

/-! Average two actual slabs of a six-dimensional convex body in
inclined coordinates. No decomposition of the integral is assumed. -/
open Set MeasureTheory Real Matheron.Contact.Oscillation
noncomputable section
namespace Matheron.Contact.Tangential

def slab (K : Set Chart) (a b : ℝ) := K ∩ Prod.fst ⁻¹' Ioc a b

def block (K : Set Chart) (G : Chart → ℂ) (a b : ℝ) :=
  ∫ z in slab K a b, E z.1 * G z

def pairedBlock (K : Set Chart) (G : Chart → ℂ) (W R : ℝ) :=
  (block K G R (W-R) + block K G (R+π) (W-R-π)) / 2

def complexWeight (V : Chart →ᴬ[ℝ] ℂ) (z : Chart) := Complex.I * Complex.exp (V z)

variable {K : Set Chart} {G : Chart → ℂ} {g : Chart → ℝ} {a b C L W q R : ℝ}

private theorem slab_int (k : IsCompact K) {G : Chart → ℂ} (cg : Continuous G) (a b : ℝ) :
    IntegrableOn G (slab K a b) :=
  (cg.continuousOn.integrableOn_compact k).mono_set inter_subset_left

private theorem continuous_E : Continuous E := by unfold E; fun_prop

theorem block_eq (k : IsCompact K) (cg : Continuous g) (nonneg : ∀ z ∈ K, 0 ≤ g z)
    (ab : a ≤ b) :
    block K (fun z => g z) a b = ∫ x in a..b, oscillate (density (under K g)) x := by
  let G (z : Chart) := E z.1 * (g z : ℂ)
  have ms : MeasurableSet (slab K a b) :=
    k.measurableSet.inter (measurable_fst measurableSet_Ioc)
  have int : Integrable ((slab K a b).indicator G) ((volume : Measure ℝ).prod volume) :=
    (integrable_indicator_iff ms).mpr (slab_int k
      ((continuous_E.comp continuous_fst).mul (Complex.continuous_ofReal.comp cg)) a b)
  rw [block,Measure.volume_eq_prod,← integral_indicator ms,integral_prod _ int,
    intervalIntegral.integral_of_le ab,← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Ioc a b
  · rw [indicator_of_mem hx,oscillate,density_under k cg nonneg,
      ← integral_complex_ofReal,← integral_const_mul,
      ← integral_indicator (compact_section5 k x).measurableSet]
    apply integral_congr_ae
    filter_upwards with y
    have m : (x,y) ∈ slab K a b ↔ y ∈ section5 K x :=
      ⟨fun h => h.1,fun h => ⟨h,hx⟩⟩
    by_cases h : y ∈ section5 K x
    · rw [indicator_of_mem (m.mpr h),indicator_of_mem h]
    rw [indicator_of_notMem (mt m.mp h),indicator_of_notMem h]
  simp [slab,indicator,hx]

private theorem block_split (k : IsCompact K) {g₀ g₁ g₂ : Chart → ℝ}
    (c₀ : Continuous g₀) (c₁ : Continuous g₁) (c₂ : Continuous g₂)
    (e : ∀ x, G x =
      (1-Complex.I) * (g₀ x:ℂ) + Complex.I * (g₁ x:ℂ) - (g₂ x:ℂ)) (a b : ℝ) :
    block K G a b = (1-Complex.I) * block K (fun z => g₀ z) a b +
      Complex.I * block K (fun z => g₁ z) a b - block K (fun z => g₂ z) a b := by
  have int {g : Chart → ℝ} (c : Continuous g) :
      Integrable (fun z : Chart => E z.1 * (g z:ℂ)) (volume.restrict (slab K a b)) :=
    slab_int k ((continuous_E.comp continuous_fst).mul (Complex.continuous_ofReal.comp c)) a b
  have p := (int c₀).const_mul (1-Complex.I)
  have q := (int c₁).const_mul Complex.I
  have sum : Integrable (fun z : Chart =>
      (1-Complex.I) * (E z.1 * (g₀ z : ℂ)) + Complex.I * (E z.1 * (g₁ z : ℂ)))
      (volume.restrict (slab K a b)) := p.add q
  unfold block
  rw [← integral_const_mul,← integral_const_mul,← integral_add p q,← integral_sub sum (int c₂)]
  apply integral_congr_ae
  filter_upwards with z
  rw [e]
  ring

theorem paired_split (k : IsCompact K) {g₀ g₁ g₂ : Chart → ℝ}
    (c₀ : Continuous g₀) (c₁ : Continuous g₁) (c₂ : Continuous g₂)
    (e : ∀ x, G x =
      (1-Complex.I) * (g₀ x:ℂ) + Complex.I * (g₁ x:ℂ) - (g₂ x:ℂ)) (W R : ℝ) :
    pairedBlock K G W R =
      (1-Complex.I) * pairedBlock K (fun z => g₀ z) W R +
      Complex.I * pairedBlock K (fun z => g₁ z) W R - pairedBlock K (fun z => g₂ z) W R := by
  unfold pairedBlock
  rw [block_split k c₀ c₁ c₂ e,block_split k c₀ c₁ c₂ e]
  ring

end Matheron.Contact.Tangential
