import SignedCap

/-! Reconstruction of a full row from its two endpoint densities.
The negative sign in the reflected chart comes from conjugating i. -/
open Set MeasureTheory Real Matheron.Contact.Oscillation
open scoped ComplexConjugate
noncomputable section
namespace Matheron.Contact.Tangential
local notation "Y" => EuclideanSpace ℝ (Fin 4)

private theorem wave_neg (b t : ℝ) (z : Base) : wave (-b) t z = -conj (wave b t z) := by
  simp only [wave,map_mul,Complex.conj_ofReal,Complex.conj_I,← Complex.exp_conj,
    Complex.ofReal_neg,neg_mul,mul_neg]

private theorem flip_sample {g h : Density} {a c Z : ℂ} (b t r M : ℝ)
    (d : ∀ z, a * g z = c * conj (h z) * Complex.exp Z) :
    a * sample g (-b) t r M = -c * conj (sample h b t r M) * Complex.exp Z := by
  simp only [sample,← integral_conj,← integral_const_mul,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with z
  rw [wave_neg,mul_left_comm a,d,map_mul]
  ring

namespace SlabChart

/-- Only pointwise identities of the two section weights are required. -/
structure EndWeights (A : SlabChart) (pack : ℝ × Y → Five) (W k b t : ℝ)
    (off Z : ℂ) (upper lower : Density) : Prop where
  top : A.traceWeight pack 0 k t = upper
  bottom : ∀ z, E W * A.traceWeight pack W (-b) t z = off * conj (lower z) * Complex.exp Z

variable {A : SlabChart} {pack : ℝ × Y → Five} {W k b t R M : ℝ}
    {off Z : ℂ} {upper lower : Density}

theorem EndWeights.remainder (h : A.EndWeights pack W k b t off Z upper lower)
    (hc : IsCompact A.body) (hp : MeasurePreserving pack) (hk : 0 < k) (hb : 0 < b)
    (wide : 2*R ≤ W) (front : A.Fits pack 0 k t (R/k) M)
    (back : A.Fits pack W (-b) t (R/b) M) :
    A.total - (sample upper k t (R/k) M - off * conj (sample lower b t (R/b) M) * Complex.exp Z) =
      block A.body (complexWeight A.exponent) R (W-R) := by
  have up := signed_cap hc hp hk.ne' front
  have dn := signed_cap hc hp (neg_ne_zero.mpr hb.ne') back
  rw [show {x : Chart | (x.1-0)/k ≤ R/k} = {x | x.1 ≤ R} by
    ext x; simp [div_le_div_iff_of_pos_right hk],h.top,show E 0 = 1 by simp [E],one_mul] at up
  rw [show {x : Chart | (x.1-W)/(-b) ≤ R/b} = {x | W-R ≤ x.1} by
    ext x
    simp only [mem_ofPred_eq,div_neg,← neg_div,div_le_div_iff_of_pos_right hb]
    constructor <;> intro hx <;> linarith,
    flip_sample b t (R/b) M h.bottom] at dn
  rw [← cut hc wide,up,dn]
  ring

theorem Fits.mono (h : A.Fits pack W b t R M) {r : ℝ} (le : r ≤ R) :
    A.Fits pack W b t r M :=
  fun z hz => h z (le_trans hz (add_le_add_left le _))

theorem row (D : Ends) (δ : ℕ → ℝ) (offset : ℕ → ℂ) (i : Input)
    (h : A.EndWeights pack W k b (slope δ t i) (offset i.1) i.2.2 (D.upper i) (D.lower i))
    (hc : IsCompact A.body) (hp : MeasurePreserving pack) (hk : 0 < k) (hb : 0 < b)
    (wide : 2*R + 2*π ≤ W)
    (front : A.Fits pack 0 k (slope δ t i) ((R+π)/k) M)
    (back : A.Fits pack W (-b) (slope δ t i) ((R+π)/b) M) :
    A.total - D.approx δ k b t offset (R,M,i) = A.value W R := by
  have first := h.remainder hc hp hk hb (R := R) (by linarith [pi_pos])
    (front.mono (div_le_div_of_nonneg_right (by linarith [pi_pos]) hk.le))
    (back.mono (div_le_div_of_nonneg_right (by linarith [pi_pos]) hb.le))
  have second := h.remainder hc hp hk hb (R := R+π) (by linarith) front back
  rw [← sub_sub,add_div,add_div] at second
  simp only [Ends.approx,averaged,physical,value,pairedBlock,← first,← second,
    map_div₀,map_add,map_ofNat]
  ring

end SlabChart
end Matheron.Contact.Tangential
