import SectorBound

/-! Simultaneous high zeros with vanishing ambient shift must be
asymptotically vertical. The projections of the two bodies can
differ. The only required alignment is their common lifted axis. -/
open Set MeasureTheory MeasureTheory.Measure Filter Matheron.Boundary
open scoped NNReal Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (E ≃L[ℝ] (X × Y))

variable {K L : Set E} {e e' : Frame} {D D' : Set X} {n n' : X}
    {hd : Body D} {hd' : Body D'} {v : ℕ → V} {w : ℕ → ℂ}

private theorem half_sector (h : RealContact K e D hd n) (unit : ‖n‖ = 1)
    (small : Tendsto v atTop (𝓝 0)) (large : Tendsto (fun j => |(w j).im|) atTop atTop)
    (zero : ∀ j, exponentialTransform K (v j + w j • baseAxis e n) = 0)
    {ε : ℝ} (pos : 0 < ε) : ∀ᶠ j in atTop, (w j).re < ε*|(w j).im| := by
  by_contra fail
  have bad : ∃ᶠ j in atTop, ε*|(w j).im| ≤ (w j).re := by
    intro ev
    exact fail (ev.mono fun _ h => lt_of_not_ge h)
  obtain ⟨φ,mφ,bd⟩ := extraction_of_frequently_atTop bad
  have grows : Tendsto (fun j => (w (φ j)).re) atTop atTop :=
    tendsto_atTop_mono bd ((large.comp mφ.tendsto_atTop).const_mul_atTop pos)
  have bound : ∀ᶠ j in atTop, ‖w (φ j)‖ ≤ (1+ε⁻¹)*(w (φ j)).re := by
    filter_upwards [grows.eventually (eventually_ge_atTop 0)] with j posj
    let z := w (φ j)
    have cmp : |z.im| ≤ ε⁻¹*z.re := (le_inv_mul_iff₀ pos).mpr (bd j)
    calc
      ‖z‖ = ‖(z.re:ℂ) + z.im * Complex.I‖ := by rw [Complex.re_add_im]
      _ ≤ ‖(z.re:ℂ)‖ + ‖(z.im:ℂ) * Complex.I‖ := norm_add_le _ _
      _ ≤ (1+ε⁻¹)*z.re := by
        rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg posj,
          Complex.norm_real,Real.norm_eq_abs,add_mul,one_mul]
        exact add_le_add_right cmp _
  obtain ⟨j,hj⟩ := (h.sector (z := w ∘ φ) unit (by positivity : 0 < 1+ε⁻¹)
    (small.comp mφ.tendsto_atTop) grows bound).exists
  exact hj (zero _)

theorem RealContact.vertical (left : RealContact K e D hd n) (unit : ‖n‖ = 1)
    (right : RealContact L e' D' hd' n') (unit' : ‖n'‖ = 1)
    (align : baseAxis e n = baseAxis e' n')
    (small : Tendsto v atTop (𝓝 0)) (large : Tendsto (fun j => |(w j).im|) atTop atTop)
    (zero : ∀ j, exponentialTransform K (v j + w j • baseAxis e n) = 0 ∧
      exponentialTransform L (-(v j + w j • baseAxis e n)) = 0) :
    Tendsto (fun j => (w j).re / (w j).im) atTop (𝓝 0) := by
  have neg : Tendsto (fun j => -(v j)) atTop (𝓝 0) := by simpa using small.neg
  have imag : Tendsto (fun j => |(-w j).im|) atTop atTop := by simpa only [Complex.neg_im, abs_neg] using large
  have rev (j) : exponentialTransform L (-v j + (-w j) • baseAxis e' n') = 0 := by
    rw [← align,← (zero j).2]
    congr 1
    ext1 x
    change -(v j x) + -(w j) * baseAxis e n x = -(v j x + w j * baseAxis e n x)
    rw [neg_mul,neg_add]
  refine Metric.tendsto_nhds.mpr ?_
  intro ε pos
  filter_upwards [half_sector left unit small large (fun j => (zero j).1) pos,
    half_sector right unit' neg imag rev pos,large.eventually (eventually_gt_atTop 0)]
    with j hi lo pj
  rw [Complex.neg_im,abs_neg,Complex.neg_re] at lo
  rw [Real.dist_eq,sub_zero,abs_div,div_lt_iff₀ pj]
  exact abs_lt.mpr ⟨neg_lt.mp lo,hi⟩

end Matheron.Contact
