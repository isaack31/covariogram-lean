import HorizontalBarycentre

open Set Module MeasureTheory
open scoped Pointwise
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

open Filter
variable {D : Set Base} {r : Base → ℝ}

theorem PlanarCase.mass (h : PlanarCase D r) : 0 < volume.real D := by
  let : (volume : Measure Base).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  exact ENNReal.toReal_pos ((isOpen_interior.measure_pos volume h.full).trans_le
    (measure_mono interior_subset)).ne' h.compact.measure_lt_top.ne

/-- A line cannot strictly separate even one interior point of the two
parts of a base cut at the mean, while weakly separating the rest. -/
theorem PlanarCase.no_separator (h : PlanarCase D r) (j : ℕ) (hj : j ∈ ({1,2} : Set ℕ))
    (l : Base →L[ℝ] ℝ) (d m : ℝ) (avg : m * volume.real D = ∫ x in D, r x ^ j)
    (side : ∀ x ∈ D, 0 ≤ (l x-d)*(r x ^ j-m)) :
    ∀ x ∈ interior D, (l x-d)*(r x ^ j-m) = 0 := by
  let : (volume : Measure Base).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have i := h.parity.barycentres h.compact h.continuous j hj l
  rw [← avg,mul_right_comm m] at i
  have b := mul_right_cancel₀ h.mass.ne' i
  have ir : IntegrableOn (fun x => r x ^ j) D := (h.continuous.pow j).integrableOn_compact h.compact
  have il : IntegrableOn l D := l.continuous.continuousOn.integrableOn_compact h.compact
  have ilr : IntegrableOn (fun x => l x * r x ^ j) D :=
    (l.continuous.continuousOn.mul (h.continuous.pow j)).integrableOn_compact h.compact
  have im : IntegrableOn (fun _ => m) D := integrableOn_const h.compact.measure_lt_top.ne
  have iu : IntegrableOn (fun x => l x * r x ^ j - m*l x) D := ilr.sub (il.const_mul m)
  have iw : IntegrableOn (fun x => d*(r x ^ j - m)) D := (ir.sub im).const_mul d
  let f (x : Base) := (l x-d)*(r x ^ j-m)
  have c : ContinuousOn f D :=
    (l.continuous.continuousOn.sub continuousOn_const).mul
      ((h.continuous.pow j).sub continuousOn_const)
  have zero : ∫ x in D, f x = 0 := by
    have e : f = fun x => (l x * r x ^ j - m*l x) - d*(r x ^ j - m) := by
      funext x
      unfold f
      ring
    rw [e,integral_sub iu iw,
      integral_sub ilr (il.const_mul m),integral_const_mul,integral_const_mul,
      integral_sub ir im,setIntegral_const,
      smul_eq_mul,b,← avg,mul_comm (volume.real D) m]
    ring
  intro x hx
  by_contra ne
  have n := mem_interior_iff_mem_nhds.mp hx
  have pos : 0 < ∫ y in D, f y := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem h.compact.measurableSet side)
      (c.integrableOn_compact (μ := volume) h.compact)).mpr
    exact Measure.measure_pos_of_mem_nhds volume
      (inter_mem ((c.continuousAt n).eventually_ne ne) n)
  exact pos.ne zero.symm

theorem PlanarCase.not_affine (h : PlanarCase D r) (l : Base →L[ℝ] ℝ) (b : ℝ)
    (eq : ∀ x ∈ D, r x = l x + b) : False := by
  let m := (∫ x in D, r x) / volume.real D
  have avg : m * volume.real D = ∫ x in D, r x ^ 1 := by
    simp only [pow_one]
    exact div_mul_cancel₀ _ h.mass.ne'
  have e (x) (hx : x ∈ D) : l x - (m-b) = r x ^ 1 - m := by rw [eq x hx,pow_one];ring
  have a := h.no_separator 1 (by simp) l (m-b) m avg
    (fun x hx => by rw [e x hx];exact mul_self_nonneg _)
  have flat (x) (hx : x ∈ interior D) : r x = m := by
    have z := a x hx
    rw [e x (interior_subset hx),pow_one,mul_self_eq_zero,sub_eq_zero] at z
    exact z
  obtain ⟨x,hx,y,hy,_,_,ne,_⟩ := h.varies
  exact ne ((flat x hx).trans (flat y hy).symm)

local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {K L P Q : Set E₆} {p q z : E₆ →ₗ[ℝ] Base} {C F : Set Base}
    {r s : Base → ℝ}

/-- With affine scale functions this eliminates the planar alternative.
Neither centre map is constrained. -/
theorem product_of_affine_scales
    (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (bad : ¬ Equivalent K L) (a : AmbiguousSplit K L P Q)
    (ap : ¬ HasCentre ((directions Q).mkQ '' K)) (aq : ¬ HasCentre ((directions P).mkQ '' K))
    (kp : LinearMap.ker p = directions Q) (kq : LinearMap.ker q = directions P)
    (iz : Function.Injective (z.comp (directions P ⊓ directions Q : Submodule ℝ E₆).subtype))
    (c : Template C) (d : Template F) (H : Sections P p z C r) (J : Sections Q q z F s)
    (l m : Base →L[ℝ] ℝ) (u v : ℝ)
    (er : ∀ x ∈ p '' P, r x = l x + u) (es : ∀ y ∈ q '' Q, s y = m y + v) :
    ((∀ x ∈ p '' P, ∀ y ∈ p '' P, r x = r y) ∨
      (∀ x ∈ q '' Q, ∀ y ∈ q '' Q, s x = s y)) ∧ ProductPair K L := by
  have cr : ContinuousOn r (p '' P) :=
    (l.continuous.add continuous_const).continuousOn.congr er
  have cs : ContinuousOn s (q '' Q) :=
    (m.continuous.add continuous_const).continuousOn.congr es
  rcases planar_alternative hK hL eq bad a ap aq kp kq iz c d H J cr cs with a | b | b
  · exact a
  · exact (b.not_affine l u er).elim
  · exact (b.not_affine m v es).elim

end Matheron.Fibre.Modes.Horizontal
