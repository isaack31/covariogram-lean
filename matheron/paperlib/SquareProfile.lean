import HorizontalRank

open Set MeasureTheory
open scoped Pointwise Classical Topology
noncomputable section
namespace Matheron.Fibre.Modes

/-- After taking the diagonal coordinate on the common plane, a square
of half-side r adds 2r to each side of the projected interval. -/
structure Profile where
  D : Set Base
  k : IsCompact D
  c : Base → ℝ
  r : Base → ℝ
  pos : ∀ x ∈ D, 0 ≤ r x
  meas : Measurable (fun x => (c x,r x))
  bounded : ∃ S : Set Base, IsCompact S ∧ ∀ x ∈ D, (c x,r x) ∈ S
  cc : ∀ x ∈ interior D, ContinuousAt c x
  cr : ∀ x ∈ interior D, ContinuousAt r x

namespace Profile
variable (P : Profile)

def col (t : ℂ) := column P.D (modes P.c P.r t)

private theorem test (F : Base → ℂ) (h : Continuous F) :
    IntegrableOn (fun x => F (P.c x,P.r x)) P.D := by
  obtain ⟨S,k,b⟩ := P.bounded
  obtain ⟨C,j⟩ := k.exists_bound_of_continuousOn h.continuousOn
  exact IntegrableOn.of_bound P.k.measure_lt_top
    (h.measurable.comp P.meas).aestronglyMeasurable C
    ((ae_restrict_mem P.k.measurableSet).mono fun x hx => j _ (b x hx))

theorem summable (t : ℂ) : SummableOn P.D (modes P.c P.r t) := by
  exact ⟨P.test (fun x => Complex.exp (t*x.1) * Complex.exp (2*t*x.2)) (by fun_prop),
    P.test (fun x => Complex.exp (t*x.1)) (by fun_prop),
    P.test (fun x => Complex.exp (t*x.1) * Complex.exp (-(2*t*x.2))) (by fun_prop)⟩

theorem continuous_col (t : ℂ) : Continuous (P.col t) := (P.summable t).continuous P.k

theorem full_col (t : ℂ) (ht : 0 < t.re) (h : Varies P.D P.r) : Full (P.col t) :=
  full_modes ht P.k (P.summable t) P.cc P.cr h

private theorem opp_interior {x : Base} (hx : x ∈ interior (-P.D)) :
    -x ∈ interior P.D := by
  change x ∈ (Homeomorph.neg Base) ⁻¹' interior P.D
  rw [Homeomorph.preimage_interior]
  exact hx

def opp : Profile where
  D := -P.D
  k := P.k.neg
  c := fun x => -P.c (-x)
  r := fun x => P.r (-x)
  pos := fun x hx => P.pos _ hx
  meas := ((P.meas.comp measurable_neg).fst.neg).prodMk (P.meas.comp measurable_neg).snd
  bounded := by
    obtain ⟨S,k,b⟩ := P.bounded
    exact ⟨(fun x : Base => (-x.1,x.2)) '' S,k.image (by fun_prop),
      fun x hx => ⟨_,b (-x) hx,rfl⟩⟩
  cc := fun x hx => ((P.cc (-x) (opp_interior P hx)).comp (continuousAt_id.neg)).neg
  cr := fun x hx => (P.cr (-x) (opp_interior P hx)).comp (continuousAt_id.neg)

theorem horizontal_opp (g : ℝ → ℂ) (f : Test) :
    horizontal P.opp.D (fun x => g (P.opp.r x)) f = horizontal P.D (fun x => g (P.r x)) (-f) := by
  let : (volume : Measure Base).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  unfold horizontal
  rw [← integral_indicator P.opp.k.measurableSet, ← integral_indicator P.k.measurableSet,
    ← integral_neg_eq_self (P.D.indicator _) volume]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : -x ∈ P.D <;> simp [opp,hx]

def Intervals (A : Set (Base × ℝ)) (h : ℝ) : Prop :=
  ∀ x, slice A x = if x ∈ P.D then Icc (P.c x - h - 2*P.r x) (P.c x + h + 2*P.r x) else ∅

variable {P} {A : Set (Base × ℝ)} {h : ℝ}

theorem Intervals.neg (H : P.Intervals A h) : P.opp.Intervals (-A) h := by
  intro x
  ext z
  change -z ∈ slice A (-x) ↔ _
  rw [H]
  by_cases hx : -x ∈ P.D
  · simp only [opp,mem_neg,hx,ite_true,mem_Icc]
    constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith
  · simp [opp,hx]

theorem Intervals.grown (H : P.Intervals A h) (hh : 0 ≤ h) :
    P.Intervals (grow A) (1+h) := by
  intro x
  change slice A x + unitSegment = _
  rw [H]
  by_cases hx : x ∈ P.D
  · have := P.pos x hx
    simp only [hx,ite_true]
    rw [unitSegment,Icc_add_Icc (by linarith) (by linarith)]
    congr 1 <;> ring
  · simp [hx]

variable {t : ℂ}

private theorem exp_end (c h r : ℝ) (t : ℂ) :
    Complex.exp (t*↑(c+h+2*r)) - Complex.exp (t*↑(c-h-2*r)) =
      Complex.exp (t*h) * (Complex.exp (t*c) * Complex.exp (2*t*r)) -
      Complex.exp (-(t*h)) * (Complex.exp (t*c) * Complex.exp (-(2*t*r))) := by
  simp only [← Complex.exp_add]
  push_cast
  ring_nf

theorem Intervals.transform (H : P.Intervals A h) (hh : 0 ≤ h)
    (k : IsCompact A) (ht : t ≠ 0) (f : Test) :
    t * Z A f t = Complex.exp (t*h) * (P.col t f).1 -
      Complex.exp (-(t*h)) * (P.col t f).2.2 := by
  have int := P.summable t
  have i := (tilted_integrable P.k int.1 f).const_mul (Complex.exp (t*h))
  have j := (tilted_integrable P.k int.2.2 f).const_mul (Complex.exp (-(t*h)))
  rw [(separate k f t).2,← integral_const_mul]
  simp only [col,column,horizontal]
  rw [← integral_const_mul,← integral_const_mul,← integral_sub i j,
    ← integral_indicator P.k.measurableSet]
  apply integral_congr_ae
  filter_upwards with x
  rw [weight,H]
  by_cases hx : x ∈ P.D
  · have := P.pos x hx
    simp only [hx,ite_true,indicator_of_mem]
    rw [interval_moment ht (by linarith),exp_end]
    simp only [modes]
    field_simp
  · simp [hx,moment]

theorem Intervals.roofs (H : P.Intervals A h) (hh : 0 ≤ h)
    (k : IsCompact A) (ht : t ≠ 0) : Roofs A t (P.col t) (P.opp.col t) := by
  let : (volume : Measure Base).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  refine ⟨Complex.exp (t*h),Complex.exp (-(t*h)),fun f => ?_⟩
  rw [← reflected k,← reflected (grow_compact k),← grow_neg]
  refine ⟨H.transform hh k ht f,H.neg.transform hh k.neg ht f,?_,?_⟩
  · rw [(H.grown hh).transform (by linarith) (grow_compact k) ht f]
    simp only [Complex.ofReal_add,Complex.ofReal_one,mul_add,mul_one,neg_add,Complex.exp_add]
  · rw [(H.neg.grown hh).transform (by linarith) (grow_compact k.neg) ht f]
    simp only [Complex.ofReal_add,Complex.ofReal_one,mul_add,mul_one,neg_add,Complex.exp_add]

end Profile

def scale (a x : Triple) : Triple := (a.1*x.1,a.2.1*x.2.1,a.2.2*x.2.2)
def Regular (a : Triple) := a.1 ≠ 0 ∧ a.2.1 ≠ 0 ∧ a.2.2 ≠ 0

theorem Full.scale_by {U : Test → Triple} (h : Full U) {a : Triple} (ha : Regular a) :
    Full (fun f => scale a (U f)) := by
  intro p hp
  have ne : scale a p ≠ 0 := by
    intro e
    simp [scale,ha.1,ha.2.1,ha.2.2,Prod.ext_iff] at e
    exact hp (Prod.ext e.1 (Prod.ext e.2.1 e.2.2))
  have e (x) : pair p (scale a x) = pair (scale a p) x := by simp only [pair,scale];ring
  simp_rw [e]
  exact h _ ne

theorem Roofs.scale_by {A : Set (Base × ℝ)} {U V : Test → Triple} {t : ℂ}
    (h : Roofs A t U V) {a : Triple} (ha : Regular a) :
    Roofs A t (fun f => scale a (U f)) (fun f => scale a (V f)) := by
  obtain ⟨x,y,h⟩ := h
  refine ⟨x/a.1,y/a.2.2,fun f => ?_⟩
  obtain ⟨p,q,r,s⟩ := h f
  simp only [p,q,r,s,scale]
  have := ha.1
  have hy := ha.2.2
  constructor
  · field_simp
  refine ⟨?_,?_,?_⟩ <;> field_simp

end Matheron.Fibre.Modes
