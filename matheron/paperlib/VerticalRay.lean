import VerticalSign
import PlanarRadius

/-! Lower bound for the vertical frequency in a John frame. -/
open Set MeasureTheory Real Matheron.FourRays Matheron.Fibre
open scoped Pointwise
noncomputable section
namespace Matheron.Boundary

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : Set E} {μ : E ≃L[ℝ] (ℝ × ℝ)} {β γ : ℝ}

theorem frame_cap (f : JohnFrame T μ β γ) {p : E} (hp : p ∈ T) (high : 1 < (μ p).2) :
    (μ p).2 ≤ 1.155 ∧ |(μ p).1| ≤ 0.42 := by
  obtain ⟨_,l,r⟩ := f.strips p hp
  exact f.ordered.cap high (abs_le.mp l).2 (abs_le.mp r).2

theorem frame_height (f : JohnFrame T μ β γ) (sym : -T = T) {p : E} (hp : p ∈ T) :
    |(μ p).2| ≤ 1.155 := by
  have up (x : E) (hx : x ∈ T) : (μ x).2 ≤ 1.155 := by
    rcases le_or_gt (μ x).2 1 with h|h
    · exact h.trans (by norm_num)
    exact (frame_cap f hx h).1
  have neg := up (-p) (by rw [← sym]; exact neg_mem_neg.mpr hp)
  rw [map_neg,Prod.snd_neg] at neg
  exact abs_le.mpr ⟨neg_le.mp neg,up p hp⟩

theorem half_width_bound {D : Set (ℝ × ℝ)} {y R : ℝ} (pos : 0 ≤ R)
    (bound : ∀ x, (y,x) ∈ D → |x| ≤ R) : width D y / 2 ≤ R := by
  have sub : slice D y ⊆ Icc (-R) R := fun x hx => abs_le.mp (bound x hx)
  have comp := measureReal_mono (μ := volume) sub (isCompact_Icc.measure_lt_top.ne)
  rw [Real.volume_real_Icc_of_le (neg_le_self pos)] at comp
  unfold width
  linarith only [comp]

private theorem half_width_disk {D : Set (ℝ × ℝ)} (k : IsCompact D)
    (disk : ∀ x y, x^2+y^2 ≤ 1 → (y,x) ∈ D)
    {r R y : ℝ} (pos : 0 ≤ r) (hyp : r^2+R^2 ≤ 1)
    (hy : y ∈ Ioc (0:ℝ) R) : r ≤ width D y / 2 := by
  have sub : Icc (-r) r ⊆ slice D y := by
    intro x hx
    apply disk x y
    rw [← sq_abs x]
    exact (add_le_add (pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) 2)
      (pow_le_pow_left₀ hy.1.le hy.2 2)).trans hyp
  have comp := measureReal_mono (μ := volume) sub (slice_compact k y).measure_lt_top.ne
  rw [Real.volume_real_Icc_of_le (neg_le_self pos)] at comp
  unfold width
  linarith only [comp]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem vertical_sign (body : Body T) (sym : -T = T) (f : JohnFrame T μ β γ) :
    0 < (areaRay T μ (rayDir (π/2)) 2.84).re := by
  let e := μ.trans (LinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearEquiv
  let D := e '' T
  have k : IsCompact D := body.compact.image e.continuous
  have neg : ∀ p ∈ D, -p ∈ D := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨-p,by rw [← sym]; exact neg_mem_neg.mpr hp,map_neg e p⟩
  have disk (x y : ℝ) (h : x^2+y^2 ≤ 1) : (y,x) ∈ D := by
    refine ⟨e.symm (y,x),f.disk _ ?_,e.apply_symm_apply _⟩
    change (e (e.symm (y,x))).2^2 + (e (e.symm (y,x))).1^2 ≤ 1
    rwa [e.apply_symm_apply]
  have strip : ∀ p ∈ D, |p.1| ≤ 1.155 := by
    rintro _ ⟨p,hp,rfl⟩
    exact frame_height f sym hp
  obtain ⟨int,eq⟩ := Panel.strip_transform k neg (by norm_num) strip 2.84
  have upper (y : ℝ) : width D y/2 ≤ 1 := by
    apply half_width_bound zero_le_one
    rintro x ⟨p,hp,h⟩
    rw [← show (μ p).1 = x from congrArg Prod.snd h]
    exact (f.strips p hp).1
  have cap (y : ℝ) (hy : 1 < y) : width D y/2 ≤ 0.42 := by
    apply half_width_bound (by norm_num)
    rintro x ⟨p,hp,h⟩
    rw [← show (μ p).1 = x from congrArg Prod.snd h]
    rw [← show (μ p).2 = y from congrArg Prod.fst h] at hy
    exact (frame_cap f hp hy).2
  have sign := vertical_positive (w := fun y => width D y/2)
    (by simpa only [mul_div_assoc] using int.div_const 2)
    (fun _ hy => half_width_disk k disk (by norm_num) (by norm_num) hy)
    (fun _ hy => half_width_disk k disk (by norm_num) (by norm_num) hy) upper cap
  simp only [← mul_div_assoc,integral_div] at sign
  have axis (p : E) : (e p).1 = (cos (π/2)*(μ p).1+sin (π/2)*(μ p).2)/1 := by
    rw [cos_pi_div_two,sin_pi_div_two,zero_mul,one_mul,zero_add,div_one]
    rfl
  obtain ⟨c,pos,lin⟩ := area_chart body e axis
  specialize lin 2.84
  rw [div_one,eq,← Complex.ofReal_mul] at lin
  rw [lin,Complex.ofReal_re]
  exact mul_pos pos (mul_pos zero_lt_two (by linarith only [sign]))

end Matheron.Boundary
