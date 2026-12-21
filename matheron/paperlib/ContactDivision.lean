import DivideCircle
import PhaseBound
import AutomaticZero

/-! Recover the common limit of the two quotients at a zero from the
actual sections. Differentiability in the inverse tilt gives the
opposite first-order coefficients. -/
open Set MeasureTheory Filter Metric
open scoped Topology
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {J : Set (X × Y)} {T : Set Y} {u : X} {s d : Y} {ℓ : Y →L[ℝ] ℂ}
    {H : ℝ × ℂ → ℂ} {F G : ℝ → ℂ → ℂ}

theorem opposite_derivatives {h : ℝ → ℂ}
    (zero : h 0 = 0) (der : DifferentiableAt ℝ h 0) :
    ∃ d : ℂ, Tendsto (fun t : ℝ => (t:ℂ) * h t⁻¹) atTop (𝓝 d) ∧
      Tendsto (fun t : ℝ => (t:ℂ) * h (-t⁻¹)) atTop (𝓝 (-d)) := by
  have ip : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact inv_ne_zero ht.ne'
  have im : Tendsto (fun t : ℝ => -t⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact neg_ne_zero.mpr (inv_ne_zero ht.ne')
  have sl := der.hasDerivAt.tendsto_slope_zero
  refine ⟨_,(sl.comp ip).congr' (Eventually.of_forall fun t => ?_),
    (sl.comp im).neg.congr' (Eventually.of_forall fun t => ?_)⟩ <;>
    simp [zero,Complex.real_smul]

private theorem cancel_derivative {h p m : ℝ → ℂ} {b : ℂ}
    (zero : h 0 = 0) (der : DifferentiableAt ℝ h 0)
    (lp : Tendsto p atTop (𝓝 b)) (lm : Tendsto m atTop (𝓝 b)) :
    Tendsto (fun t : ℝ => (t:ℂ) * (h t⁻¹ * p t + h (-t⁻¹) * m t)) atTop (𝓝 0) := by
  obtain ⟨d,pos,neg⟩ := opposite_derivatives zero der
  have e := (pos.mul lp).add (neg.mul lm)
  rw [neg_mul,add_neg_cancel] at e
  exact e.congr' (Eventually.of_forall fun t => by ring)

theorem phaseCancels.of_division (base : Body (Prod.fst '' J)) (k : IsCompact J)
    (kt : IsCompact T) (all : fits J T) (plus : tightFace J T u s) (minus : tightFace J T (-u) d)
    (c : Continuous H) (an : AnalyticOnNhd ℂ (fun z => H (0,z)) univ)
    (nz : ∃ z, H (0,z) ≠ 0)
    (af : ∀ᶠ t in atTop, Differentiable ℂ (F t))
    (ag : ∀ᶠ t in atTop, Differentiable ℂ (G t))
    (ep : ∀ᶠ t in atTop, ∀ z, phaseMean J u s (z • ℓ) t = H (t⁻¹,z) * F t z)
    (em : ∀ᶠ t in atTop, ∀ z, phaseMean J (-u) d (z • ℓ) t = H (-t⁻¹,z) * G t z)
    {w : ℂ} (zero : H (0,w) = 0) (der : DifferentiableAt ℝ (fun x => H (x,w)) 0) :
    phaseCancels J u s d (w • ℓ) := by
  obtain ⟨r,hr,b,hb,good⟩ := Liu.uniform_circle c an nz w
  let Z (z : ℂ) := ∫ x in T, Complex.exp ((z • ℓ) x)
  have bd (a : Y) (v : X) :
      ∃ B, ∀ z ∈ sphere w r, ∀ t, ‖phaseMean J v a (z • ℓ) t‖ ≤ B := by
    obtain ⟨B,hB⟩ := phaseMean_bound k base a ℓ (isCompact_sphere w r)
    exact ⟨B,fun z hz => hB z hz v⟩
  have ip := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have im : Tendsto (fun t : ℝ => -t⁻¹) atTop (𝓝 0) := by simpa using ip.neg
  have p := quotient_limit (Z := Z) (M := fun t z => phaseMean J u s (z • ℓ) t)
    ip c hr hb good af ep (bd s u) (fun z => plus.phase_limit base k kt all (z • ℓ))
  have m := quotient_limit (Z := Z) (M := fun t z => phaseMean J (-u) d (z • ℓ) t)
    im c hr hb good ag em (bd d (-u)) (fun z => minus.phase_limit base k kt all (z • ℓ))
  refine (cancel_derivative (h := fun x => H (x,w)) zero der p m).congr' ?_
  filter_upwards [ep,em] with t hp hm
  rw [hp,hm]

end Matheron.Boundary
