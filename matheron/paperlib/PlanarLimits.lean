import ChordExtraction
import ProfileLimits

/-! Compactness and the quantitative bend for rescaled planar chords. -/
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "E" => EuclideanSpace ℝ (Fin 2)

open Filter
open scoped Topology

def rescaledChord (K : Set E) (n : E) (h l u : ℝ) :=
  chordDiameter K n (h*u)/l

def chordEnvelope (C u : ℝ) := C * max 1 (u ^ ((8:ℝ)/9))

private theorem ninth_root {u : ℝ} (pu : 0 < u) :
    ∃ U : ℝ, 0 < U ∧ U^9 = u ∧ U^8 = u^((8:ℝ)/9) := by
  let U := u ^ ((↑(9:ℕ) : ℝ)⁻¹)
  refine ⟨U,Real.rpow_pos_of_pos pu _,Real.rpow_inv_natCast_pow pu.le (by decide),?_⟩
  unfold U
  rw [← Real.rpow_mul_natCast pu.le]
  congr 1
  norm_num

theorem extract_chords {K : Set E} (hK : Body K) (n : ℕ → E) (h l : ℕ → ℝ)
    {C V A c : ℝ} (hv : 2 ≤ V)
    (normals : ∀ i, ‖n i‖ = 1) (ph : ∀ i, 0 < h i) (pl : ∀ i, 0 < l i)
    (zero : Tendsto h atTop (𝓝 0))
    (top : ∀ i, chordDiameter K (n i) (h i) / l i ≤ A)
    (bot : ∀ i, c/V^8 ≤ chordDiameter K (n i) (h i/V^9) / l i)
    (grow : ∀ i, ∀ U : ℝ, 0 < U →
      chordDiameter K (n i) (h i*U^9)/l i ≤ C * max 1 (U^8)) :
    ∃ (φ : ℕ → ℕ) (L : ℝ → ℝ), StrictMono φ ∧ ConcaveOn ℝ (Ioi 0) L ∧
      MonotoneOn L (Ioi 0) ∧ L 1 ≤ A ∧ c/V^8 ≤ L (1/V^9) ∧
      ∀ u : ℝ, 0 < u → L u ∈ Icc 0 (chordEnvelope C u) ∧
        Tendsto (fun i => rescaledChord K (n (φ i)) (h (φ i)) (l (φ i)) u) atTop (𝓝 (L u)) := by
  let f (i : ℕ) := rescaledChord K (n i) (h i) (l i)
  have bd (i : ℕ) (x : ℝ) (px : 0 < x) : f i x ∈ Icc 0 (chordEnvelope C x) := by
    obtain ⟨U,pU,exp,eq⟩ := ninth_root px
    have est := grow i U pU
    rw [exp,eq] at est
    exact ⟨div_nonneg diam_nonneg (pl i).le,est⟩
  obtain ⟨d,pd,cv⟩ := uniform_concavity hK
  have sm (x : ℝ) (px : 0 < x) : ∀ᶠ i in atTop, h i*x ∈ Ioc 0 d := by
    have lim : Tendsto (fun i => h i*x) atTop (𝓝 0) := by simpa using zero.mul_const x
    exact (lim.eventually (gt_mem_nhds pd)).mono fun i hi => ⟨mul_pos (ph i) px,hi.le⟩
  have conc (x : ℝ) (px : 0 < x) (y : ℝ) (py : 0 < y)
      (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (eq : a+b = 1) :
      ∀ᶠ i in atTop, a * f i x + b * f i y ≤ f i (a*x + b*y) := by
    filter_upwards [sm x px,sm y py] with i hx hy
    have e := (cv _ (normals i)).2 hx hy ha hb eq
    simp only [smul_eq_mul] at e
    unfold f rescaledChord
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,
      show h i*(a*x+b*y) = a*(h i*x) + b*(h i*y) by ring]
    exact div_le_div_of_nonneg_right e (pl i).le
  obtain ⟨φ,L,mono,cc,lim⟩ := concave_subsequence bd conc
  have pv : 0 < V := by linarith
  refine ⟨φ,L,mono,cc,profile_monotone cc (fun u hu => (lim u hu).1.1),?_,?_,lim⟩
  · apply le_of_tendsto (lim 1 zero_lt_one).2
    exact Eventually.of_forall fun i => by simpa [f,rescaledChord] using top (φ i)
  · apply ge_of_tendsto (lim (1/V^9) (by positivity)).2
    exact Eventually.of_forall fun i => by
      simpa only [f,rescaledChord,← mul_div_assoc,mul_one] using bot (φ i)

end Matheron.Contact
