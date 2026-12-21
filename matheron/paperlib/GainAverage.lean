import FibreGain
import CapRatio
import QuadMean
import FaceTilt

/-! Average the excess first on the second base and then on the first.
Integrability is obtained from the compact image of the product. -/
open Set MeasureTheory Filter
open scoped RealInnerProductSpace Pointwise Topology
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
variable {I J : Set (X × Y)} {y : X} {v u : X} {t η : ℝ}

def innerGain (I J : Set (X × Y)) (v : X) (t : ℝ) (x : X) :=
  tiltedMean (Prod.fst '' J) v (fibreGain J (sliceAt I x)) t

def meanGain (I J : Set (X × Y)) (u v : X) (s t : ℝ) :=
  tiltedMean (Prod.fst '' I) u (innerGain I J v t) s

theorem slice_area_int (k : IsCompact I) :
    IntegrableOn (fun x => volume.real (sliceAt I x)) (Prod.fst '' I) := by
  have i := excessMass_integrable k (∅ : Set Y)
  unfold excessMass at i
  simpa using i

def jointBody (I J : Set (X × Y)) : Set ((X × X) × Y) :=
  (fun p : (X × Y) × (X × Y) => ((p.1.1,p.2.1),p.2.2+p.1.2)) '' (I ×ˢ J)

omit [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem jointBody_compact (k : IsCompact I) (l : IsCompact J) : IsCompact (jointBody I J) :=
  (k.prod l).image (by fun_prop)

theorem inner_formula (k : IsCompact I) (l : IsCompact J)
    (base : Body (Prod.fst '' J)) (v : X) (t : ℝ) :
    IntegrableOn (innerGain I J v t) (Prod.fst '' I) ∧
    ∀ x : X, (∫ y : X, ∫ z : Y, (jointBody I J).indicator
        (fun r => Real.exp ⟪t • v,r.1.2⟫) ((x,y),z)) =
      laplace (Prod.fst '' J) (t • v) * (volume.real (sliceAt I x) + innerGain I J v t x) := by
  let K := jointBody I J
  have hc : IsCompact K := jointBody_compact k l
  let w (y : X) := Real.exp ⟪t • v,y⟫
  let f (z : (X × X) × Y) := w z.1.2
  have cw : Continuous w := Real.continuous_exp.comp (innerSL ℝ (t • v)).continuous
  have cf : Continuous f := cw.comp (continuous_snd.comp continuous_fst)
  have int : Integrable (K.indicator f) (((volume : Measure X).prod volume).prod volume) :=
    (integrable_indicator_iff hc.measurableSet).mpr (cf.continuousOn.integrableOn_compact hc)
  let g (x y : X) := ∫ z : Y, K.indicator f ((x,y),z)
  have i : Integrable (fun x => ∫ y, g x y) := int.integral_prod_left.integral_prod_left
  have eq (x y : X) : g x y = w y * volume.real (sliceAt J y + sliceAt I x) := by
    have mem (z : Y) : ((x,y),z) ∈ K ↔ z ∈ sliceAt J y + sliceAt I x := by
      constructor
      · rintro ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨h,h'⟩,r⟩
        change ((a,c),d+b) = ((x,y),z) at r
        simp only [Prod.mk.injEq] at r
        obtain ⟨⟨rfl,rfl⟩,rfl⟩ := r
        exact ⟨d,h',b,h,rfl⟩
      rintro ⟨d,hd,b,hb,rfl⟩
      exact ⟨((x,b),(y,d)),⟨hb,hd⟩,rfl⟩
    rw [← integral_indicator_one ((sliceAt_compact l y).add (sliceAt_compact k x)).measurableSet,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : ((x,y),z) ∈ K
    · simp [hz,(mem z).mp hz,f]
    simp [hz,mt (mem z).mpr hz]
  let E := Prod.fst '' J
  have form : innerGain I J v t = fun x =>
      (∫ y, g x y) / laplace E (t • v) - volume.real (sliceAt I x) := by
    funext x
    have ident : (∫ y, g x y) = ∫ y in E, w y * volume.real (sliceAt J y + sliceAt I x) := by
      rw [← integral_indicator base.compact.measurableSet]
      apply integral_congr_ae
      filter_upwards with y
      rw [eq]
      by_cases hy : y ∈ E
      · rw [indicator_of_mem hy]
      have emp : sliceAt J y = ∅ := eq_empty_iff_forall_notMem.mpr
        fun z hz => hy ⟨(y,z),hz,rfl⟩
      rw [indicator_of_notMem hy,emp,empty_add,measureReal_empty,mul_zero]
    have const : IntegrableOn (fun _ : X => volume.real (sliceAt I x)) E :=
      integrableOn_const base.compact.measure_lt_top.ne
    have add : IntegrableOn (fun y => volume.real (sliceAt J y + sliceAt I x)) E := by
      rcases (sliceAt I x).eq_empty_or_nonempty with h|h
      · simpa only [h,add_empty,measureReal_empty] using const
      simpa only [Pi.add_def,fibreGain,sub_add_cancel] using
        (gain_int l (sliceAt_compact k x) h).add const
    unfold innerGain tiltedMean fibreGain
    simp_rw [mul_sub]
    rw [integral_sub (add.continuousOn_mul cw.continuousOn base.compact)
      (const.continuousOn_mul cw.continuousOn base.compact),integral_mul_const,
      sub_div,ident,show (∫ y in E, w y) = laplace (Prod.fst '' J) (t • v) from rfl,
      mul_div_cancel_left₀ _ (base.laplace_pos _).ne']
  constructor
  · rw [form]
    exact (i.integrableOn.div_const _).sub (slice_area_int k)
  intro x
  rw [form,add_sub_cancel,mul_div_cancel₀ _ (base.laplace_pos _).ne']

omit [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] in
private theorem slice_ne {x : X} (hx : x ∈ Prod.fst '' I) : (sliceAt I x).Nonempty := by
  obtain ⟨⟨x,z⟩,hz,rfl⟩ := hx
  exact ⟨z,hz⟩

private theorem inner_nn (l : IsCompact J) (base : Body (Prod.fst '' J))
    (v : X) (t : ℝ) (k : IsCompact I) (x) (hx : x ∈ Prod.fst '' I) :
    0 ≤ innerGain I J v t x :=
  tilted_mono_const base v (gain_int l (sliceAt_compact k x) (slice_ne hx))
    (gain_nonneg l (sliceAt_compact k x)) t

theorem mean_nonneg (k : IsCompact I) (l : IsCompact J) (bi : Body (Prod.fst '' I))
    (bj : Body (Prod.fst '' J)) (u v : X) (s t : ℝ) :
    0 ≤ meanGain I J u v s t :=
  tilted_mono_const bi u (inner_formula k l bj v t).1 (inner_nn l bj v t k) s

/-- An upper bound for the actual double average. -/
theorem mean_upper (k : IsCompact I) (l : IsCompact J) (ci : Convex ℝ I)
    (cj : Convex ℝ J) (dim : Module.finrank ℝ Y = 2)
    (bi : Body (Prod.fst '' I)) (bj : Body (Prod.fst '' J))
    (hy : y ∈ Prod.fst '' J) (p : 0 < η) (e : η ≤ 1)
    (inside : ∀ x ∈ Prod.fst '' I, ∃ w : Y, {w} + η • sliceAt I x ⊆ sliceAt J y)
    (u v : X) (s : ℝ) (ht : 2 ≤ t) :
    Real.exp (⟪v,y⟫ - bj.support 0 v) * (η/2) / 4 * meanGain I J u v s t ≤
      t * areaMean J v t := by
  let c := Real.exp (⟪v,y⟫ - bj.support 0 v) * (η/2) / 4
  let b := areaMean J v t
  have const : IntegrableOn (fun _ : X => b) (Prod.fst '' I) :=
    integrableOn_const bi.compact.measure_lt_top.ne
  have eq : tiltedMean (Prod.fst '' I) u (fun _ => b) s = b := by
    rw [tiltedMean,integral_mul_const]
    exact mul_div_cancel_left₀ _ (bi.laplace_pos _).ne'
  have le : ∀ x ∈ Prod.fst '' I, c * innerGain I J v t x ≤ t * b := by
    intro x hx
    obtain ⟨w,inc⟩ := inside x hx
    exact gain_upper bj l cj dim (sliceAt_compact k x) (slice_convex ci x)
      (slice_ne hx) hy p e inc v ht
  have step := tilt_order bi (inner_formula k l bj v t).1 const le u s
  rw [eq] at step
  exact step

/-- Each fixed multiple of the fibres fits near the exposed point.
The size of the cap is chosen before the first tilt. -/
theorem mean_relative (k : IsCompact I) (l : IsCompact J) (ci : Convex ℝ I)
    (cj : Convex ℝ J) (dim : Module.finrank ℝ Y = 2)
    (bi : Body (Prod.fst '' I)) (bj : Body (Prod.fst '' J))
    {x₀ : X} (hx₀ : x₀ ∈ Prod.fst '' I) (full : (interior (sliceAt I x₀)).Nonempty)
    (hy : y ∈ Prod.fst '' J)
    (cap : ∀ r : ℝ, 0 < r → ∃ d < bi.support 0 u, ∀ x ∈ Prod.fst '' I, d < ⟪u,x⟫ →
      ∃ w : Y, {w} + r • sliceAt I x ⊆ sliceAt J y)
    (v : X) {M : ℝ} (pM : 0 < M) :
    ∀ᶠ s in atTop, ∀ t : ℝ, 2 ≤ t → M * areaMean I u s ≤ t * meanGain I J u v s t := by
  let e := Real.exp (⟪v,y⟫ - bj.support 0 v)
  have pe : 0 < e := Real.exp_pos _
  let r := 4*M/e
  have pr : 0 < r := by unfold r; positivity
  obtain ⟨d,hd,fit⟩ := cap r pr
  obtain ⟨c,hc,mass⟩ := quadratic_contact bi k ci dim hx₀ full u
  let S := {x | d < ⟪u,x⟫}
  let f (x : X) := volume.real (sliceAt I x)
  have m : MeasurableSet S := (isOpen_lt continuous_const
    (innerSL ℝ u).continuous).measurableSet
  filter_upwards [cap_half bi (slice_area_int k) hd hc mass] with s half t ht
  have bound (x : X) (hx : x ∈ Prod.fst '' I) :
      2*M * S.indicator f x ≤ t * innerGain I J v t x := by
    by_cases h : x ∈ S
    · obtain ⟨w,inc⟩ := fit x hx h
      rw [indicator_of_mem h]
      have g := gain_lower bj l cj dim (sliceAt_compact k x)
        (slice_ne hx) hy pr inc v ht
      refine le_trans (le_of_eq ?_) g
      change 2*M * f x = e * (2*r*f x) / 4
      unfold r
      field_simp
    rw [indicator_of_notMem h,mul_zero]
    exact mul_nonneg (by linarith) (inner_nn l bj v t k x hx)
  refine le_trans ?_ (tilt_order bi ((slice_area_int k).indicator m) (inner_formula k l bj v t).1 bound u s)
  change tiltedMean _ _ f _ ≤ 2 * tiltedMean _ _ (S.indicator f) _ at half
  unfold areaMean
  change M * tiltedMean _ _ f _ ≤ 2*M * tiltedMean _ _ (S.indicator f) _
  linarith only [mul_le_mul_of_nonneg_left half pM.le]

end Matheron.Boundary
