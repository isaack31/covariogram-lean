import FourierTraces

/-! The two endpoint weights in a physical chart. The same computation
applies to the horizontal and transverse perturbations. -/
open Set MeasureTheory Filter Matheron.Contact.Oscillation
open scoped Topology ComplexConjugate
noncomputable section
namespace Matheron.Contact.Tangential
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "X₆" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (X₆ →L[ℝ] ℂ)
local notation "Frame" => (X₆ ≃L[ℝ] (X × Y))
variable {K L : Set X₆} {J : Set (X × Y)} {C C' : ArcChart}
  {h l h' l' : ℕ → ℝ} {v : ℕ → V} {w : ℕ → ℂ} {x H : ℝ}

def windowCoeff (w : ℕ → ℂ) (H : ℝ) (i : Input) : ℂ :=
  i.2.2 / (H:ℂ) - ((w i.1).re:ℂ)

theorem windowCoeff_limit (hw : Tendsto (fun j => (w j).re) atTop (𝓝 x))
    (H : ℝ) (y : Point) :
    Tendsto (windowCoeff w H) (near y) (𝓝 (y.2 / (H:ℂ) - (x:ℂ))) := by
  have z : Tendsto (fun i : Input => i.2.2) (near y) (𝓝 y.2) :=
    continuous_snd.continuousAt.tendsto.comp tendsto_snd
  have r : Tendsto (fun i : Input => (w i.1).re) (near y) (𝓝 x) := hw.comp tendsto_fst
  exact (z.div_const (H:ℂ)).sub (Complex.continuous_ofReal.continuousAt.tendsto.comp r)

/-- A membership identity and the exponent on that single fibre
determine the whole trace. Both are pointwise, including empty fibres. -/
theorem traceWeight_integral (S : SlabChart) (k : IsCompact J) (p : X)
    (W b t : ℝ) (z : Base) (r : Y → ℂ)
    (mem : ∀ y, foldCap packFive W b t (z,y) ∈ S.body ↔ y ∈ sec4 J p)
    (ph : ∀ y ∈ sec4 J p, S.exponent (foldCap packFive W b t (z,y)) = r y) :
    S.traceWeight packFive W b t z = ∫ y in sec4 J p, Complex.exp (r y) := by
  rw [SlabChart.traceWeight,← integral_indicator (sec4_compact k p).measurableSet]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ sec4 J p
  · rw [indicator_of_mem ((mem y).mpr hy),indicator_of_mem hy,ph y hy]
  rw [indicator_of_notMem (mt (mem y).mp hy),indicator_of_notMem hy]

private theorem bottom_exp (w : ℕ → ℂ) (pH : H ≠ 0) (i : Input) (u : ℂ) (d : ℝ) :
    Complex.exp (u + windowCoeff w H i * (↑(H-d) : ℂ)) =
      (Real.exp (-(w i.1).re * H):ℂ) *
        Complex.exp (u + -windowCoeff w H i * (d:ℂ)) * Complex.exp i.2.2 := by
  have coeff : windowCoeff w H i * (H:ℂ) = i.2.2 - ((w i.1).re:ℂ) * H := by
    rw [windowCoeff,sub_mul,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr pH)]
  rw [Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add]
  congr 1
  rw [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_neg,mul_sub,coeff]
  ring

/-- Only the factor from the full depth H has to be pulled outside.
The centre o remains the upper origin at both ends of this row. -/
theorem windowEnds_match (k : IsCompact K) (e : Frame) (C C' : ArcChart)
    (h l h' l' : ℕ → ℝ) (v : Input → V) (o : X₆) (w : ℕ → ℂ) (pH : H ≠ 0)
    (S : SlabChart) (W a b t : ℝ) (i : Input)
    (top : ∀ z y, foldCap packFive 0 a t (z,y) ∈ S.body ↔
      y ∈ sec4 (e '' K) (C.fromEnd (l i.1) (h i.1) z))
    (front : ∀ z,
      let p := C.fromEnd (l i.1) (h i.1) z
      ∀ y ∈ sec4 (e '' K) p, S.exponent (foldCap packFive 0 a t (z,y)) =
        v i (e.symm (p,y) - o) + windowCoeff w H i * (↑(h i.1 * z.2) : ℂ))
    (bottom : ∀ z y, foldCap packFive W (-b) t (z,y) ∈ S.body ↔
      y ∈ sec4 (e '' K) (C'.fromEnd (l' i.1) (h' i.1) z))
    (back : ∀ z,
      let p := C'.fromEnd (l' i.1) (h' i.1) z
      ∀ y ∈ sec4 (e '' K) p, S.exponent (foldCap packFive W (-b) t (z,y)) =
        v i (e.symm (p,y) - o) + windowCoeff w H i * (↑(H - h' i.1 * z.2) : ℂ)) :
    let P := driftingEnds K e C C' h l h' l' v o (windowCoeff w H)
    S.EndWeights packFive W a b t ((Real.exp (-(w i.1).re * H):ℂ) * E W) i.2.2
      (P.upper i) (P.lower i) := by
  have ke := k.image e.continuous
  constructor
  · funext z
    let p := C.fromEnd (l i.1) (h i.1) z
    let r (y : Y) := v i (e.symm (p,y) - o) +
      windowCoeff w H i * (↑(h i.1 * z.2) : ℂ)
    exact traceWeight_integral S ke p 0 a t z r (top z) (front z)
  intro z
  let p := C'.fromEnd (l' i.1) (h' i.1) z
  let r (y : Y) := v i (e.symm (p,y) - o) +
    windowCoeff w H i * (↑(H - h' i.1 * z.2) : ℂ)
  rw [traceWeight_integral S ke p W (-b) t z r (bottom z) (back z)]
  simp only [driftingEnds,driftingEnd,Complex.conj_conj,← integral_const_mul,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  simp only [r,p]
  rw [bottom_exp w pH i]
  ring

end Matheron.Contact.Tangential
