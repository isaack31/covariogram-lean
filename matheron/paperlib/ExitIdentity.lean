import ExitExpansion
import ExitLimit

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}
    {A B : C(E, ℝ)} {p q : E → E → ℝ}

namespace Exit
open scoped FourierTransform

theorem compare (hK : Body K) (hL : Body L) {f g : E → ℝ}
    (hf : MemLp f 2 (volume.restrict K)) (hg : MemLp g 2 (volume.restrict L))
    (a : E) (e : energy a (K.indicator f) = energy a (L.indicator g))
    (e₀ : energy a (unit K) = energy a (unit L))
    (d : (∫ x in K, (f x - 1)^2) = ∫ y in L, (g y - 1)^2) :
    |(∫ x in K, test K a x * (f x - 1)) - (∫ y in L, test L a y * (g y - 1))| ≤
      2 * ∫ x in K, (f x - 1)^2 := by
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.compact.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict L) := isFiniteMeasure_restrict.mpr hL.compact.measure_lt_top.ne
  have mf : MemLp (fun x => f x - 1) 2 (volume.restrict K) := hf.sub (memLp_const (1:ℝ))
  have mg : MemLp (fun y => g y - 1) 2 (volume.restrict L) := hg.sub (memLp_const (1:ℝ))
  obtain ⟨k,k'⟩ := remainder hK mf a
  obtain ⟨l,l'⟩ := remainder hL mg a
  rw [expansion hK hf,expansion hL hg,e₀] at e
  rw [← d] at l'
  exact abs_le.mpr ⟨by linarith only [e,k',l],by linarith only [e,l',k]⟩

private theorem scale (K : Set E) (a : E) (p : E → E → ℝ) (t : ℝ) (v : E) :
    (∫ x in K, test K a x * increment p v t x) =
      t⁻¹ * ∫ x in K, test K a x * (p (t • v) x - 1) := by
  rw [← integral_const_mul]
  simp only [increment,mul_left_comm]

/-- The symmetric exit test has the same limit on the Fourier side as the
linear coordinate on the comparison body. No regularity of the boundary. -/
theorem identity (hK : Body K) (hL : Body L)
    (h : ShiftFamily K A B p) (g : ShiftFamily L A (reflect B) q)
    (wgt : WeightIdentity K L p q) (a v : E)
    (e : ∀ w, energy a (K.indicator (p w)) = energy a (L.indicator (Tilt w))) :
    Tendsto (fun t => ∫ y in K, test K a y * increment p v t y) (𝓝[>] 0)
      (𝓝 (∫ y in L, test L a y * ⟪v,y⟫)) := by
  have ek : K.indicator (p 0) = unit K := by
    funext x
    by_cases hx : x ∈ K
    · simp [hx,unit,h.zero x hx]
    · simp [hx,unit]
  have el : L.indicator (Tilt 0) = unit L := by
    funext x
    by_cases hx : x ∈ L <;> simp [hx,unit,Tilt]
  have e₀ := e 0
  rw [ek,el] at e₀
  have z := (distance_limit hK hL h g wgt v).const_mul 2
  rw [mul_zero] at z
  have limit := tilt_limit hL a v
  have err : Tendsto (fun t =>
      (∫ y in K, test K a y * increment p v t y) -
      (∫ y in L, test L a y * increment Tilt v t y)) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ z
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    rw [scale K,scale L,← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr ht),
      mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (compare hK hL (h.memLp _) (tilt_memLp hL _) a
      (e _) e₀ (h.distance hK hL g wgt _)) (inv_pos.mpr ht).le
  simpa only [sub_add_cancel,zero_add] using err.add limit

end Exit

end Matheron
