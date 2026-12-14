import ShiftDistance
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}
    {A B : C(E, ℝ)} {p q : E → E → ℝ}

namespace Exit
open scoped FourierTransform

def jump (a : E) (f : E → ℝ) (x : E) : ℝ := f x - f (x-a)

def energy (a : E) (f : E → ℝ) := ∫ x, jump a f x ^ 2

theorem jump_mem {f : E → ℝ} (hf : MemLp f 2) (a : E) : MemLp (jump a f) 2 :=
  hf.sub (hf.comp_measurePreserving (measurePreserving_sub_right volume a))

private theorem lifted {f : E → ℝ} (hf : Integrable f) (a : E) :
    Integrable (fun x => (jump a f x : ℂ)) := (hf.sub (hf.comp_sub_right a)).ofReal

theorem energy_eq {f g : E → ℝ} (hf : Integrable f) (sf : MemLp f 2)
    (hg : Integrable g) (sg : MemLp g 2)
    (m : ∀ ξ, ‖𝓕 (fun x => (f x : ℂ)) ξ‖ = ‖𝓕 (fun x => (g x : ℂ)) ξ‖) (a : E) :
    energy a f = energy a g := by
  have eq (h : E → ℝ) (hh : Integrable h) (ξ : E) :
      𝓕 (fun x => (jump a h x : ℂ)) ξ =
      (1 - (Real.fourierChar (-⟪a,ξ⟫) : ℂ)) * 𝓕 (fun x => (h x : ℂ)) ξ := by
    let H := fun x => (h x : ℂ)
    have id : (fun x => (jump a h x : ℂ)) = H - fun x => H (x-a) := by
      ext1 x
      simp only [jump,Complex.ofReal_sub,Pi.sub_apply,H]
    have hi : Integrable H := hh.ofReal
    rw [id,hi.fourier_sub (hi.comp_sub_right a),Pi.sub_apply,
      TauCeti.fourier_comp_sub_const,Circle.smul_def,sub_mul,one_mul,smul_eq_mul]
  have e := equal_energy (lifted hf a) (jump_mem sf a).ofReal (lifted hg a)
    (jump_mem sg a).ofReal (fun ξ => by rw [eq f hf, eq g hg, norm_mul, norm_mul, m])
  simpa only [energy,Complex.norm_real,Real.norm_eq_abs,sq_abs] using e

theorem indicator_mem (hK : Body K) {f : E → ℝ} (h : MemLp f 2 (volume.restrict K)) :
    Integrable (K.indicator f) ∧ MemLp (K.indicator f) 2 := by
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.compact.measure_lt_top.ne
  exact ⟨(integrable_indicator_iff hK.compact.measurableSet).mpr (h.integrable (by norm_num)),
    (memLp_indicator_iff_restrict hK.compact.measurableSet.nullMeasurableSet).mpr h⟩

theorem energy_shifts (hK : Body K) (hL : Body L) {α β : E → E → ℂ}
    (k : FourierFamily K α β p) (l : FourierFamily L α (reverseFactor β) q)
    (herm : ∀ ξ x, β (-ξ) x = starRingEnd ℂ (β ξ x)) (a w : E) :
    energy a (K.indicator (p w)) = energy a (L.indicator (Tilt w)) := by
  obtain ⟨i,s⟩ := indicator_mem hK (k.square w)
  obtain ⟨j,r⟩ := indicator_mem hL (tilt_memLp hL w)
  apply energy_eq i s j r _ a
  intro ξ
  have f : (fun x => ((K.indicator (p w) x : ℝ) : ℂ)) = tilted K (p w) 0 := by
    ext1 x
    by_cases hx : x ∈ K <;> simp [tilted,hx,Tilt]
  have g : (fun x => ((L.indicator (Tilt w) x : ℝ) : ℂ)) = tilted L (q 0) w := by
    ext1 x
    by_cases hx : x ∈ L
    · simp [tilted,hx,l.zero x hx]
    · simp [tilted,hx]
  rw [f,g]
  exact k.modulus l herm 0 w ξ

end Exit

end Matheron
