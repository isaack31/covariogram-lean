import HorizontalArea

open Set Module MeasureTheory
open scoped Pointwise
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {P Q : Set E₆} {p q z : E₆ →ₗ[ℝ] Base} {C F D E : Set Base}
    {r s : Base → ℝ} {a : Triple}

def col (D : Set Base) (r : Base → ℝ) := column D (powers r)

theorem opposed (k : IsCompact E) (s : Base → ℝ) (g : Test) :
    col (-E) (fun x => s (-x)) g = col E s (-g) := by
  let : (volume : Measure Base).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have eq (m : ℕ) : horizontal (-E) (fun x => (s (-x) : ℂ)^m) g =
      horizontal E (fun x => (s x : ℂ)^m) (-g) := by
    unfold horizontal
    rw [← integral_indicator k.neg.measurableSet,← integral_indicator k.measurableSet,
      ← integral_neg_eq_self (E.indicator _) volume]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : -x ∈ E <;> simp [h]
  exact Prod.ext (eq 2) (Prod.ext (eq 1) (eq 0))

theorem from_areas {K : Set Chart} (h : IsCompact K)
    (k : IsCompact D) (l : IsCompact E) (cr : ContinuousOn r D) (cs : ContinuousOn s E)
    (law : ∀ x y, Square.diag (fibre K (x,y)) 0 = (D ×ˢ E).indicator
      (fun z => pair (powers r z.1) (scale a (swap (powers s z.2)))) (x,y)) (f g : Test) :
    laplace K (diagonal f g 0) = pair (col D r f) (scale a (swap (col E s g))) := by
  have i := summable l cs
  have j : SummableOn E (fun x => swap (powers s x)) := ⟨i.2.2,i.2.1,i.1⟩
  have d : swap (col E s g) = column E (fun x => swap (powers s x)) g := rfl
  rw [d,← show column D (powers r) f = col D r f from rfl,← tensor k l (summable k cr) j,
    ← integral_indicator (k.measurableSet.prod l.measurableSet),separate_plane h]
  apply integral_congr_ae
  filter_upwards with z
  obtain ⟨x,y⟩ := z
  rw [law]
  by_cases hx : (x,y) ∈ D ×ˢ E
  · rw [indicator_of_mem hx,indicator_of_mem hx]
  · rw [indicator_of_notMem hx,indicator_of_notMem hx,mul_zero]

variable {e : E₆ ≃ₗ[ℝ] Chart} {u v : Base}

theorem sections_transform (k : IsCompact P) (l : IsCompact Q)
    (H : Sections P p z C r) (J : Sections Q q z F s)
    (cr : ContinuousOn r (p '' P)) (cs : ContinuousOn s (q '' Q)) (law : AreaLaw C F a)
    (he : ∀ x, e x = ((p x,q x),z x))
    (gp : ∀ w ∈ P, q w = u) (fq : ∀ w ∈ Q, p w = v) (f g : Test) :
    laplace ((fun w => e w - ((v,u),0)) '' (P+Q)) (diagonal f g 0) =
      pair (col (p '' P) r f) (scale a (swap (col (q '' Q) s g))) := by
  have ce : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  apply from_areas (K := (fun w => e w - ((v,u),0)) '' (P+Q))
    ((k.add l).image (ce.sub continuous_const))
    (k.image p.continuous_of_finiteDimensional) (l.image q.continuous_of_finiteDimensional) cr cs
  intro x y
  rw [fibre_add he gp fq]
  by_cases b : (x,y) ∈ (p '' P) ×ˢ (q '' Q)
  · obtain ⟨t,d,i⟩ := H x b.1
    obtain ⟨m,w,j⟩ := J y b.2
    rw [i,j,add_add_add_comm,singleton_add_singleton,area_shift,law _ _ t m,indicator_of_mem b]
    simp only [pair,powers,scale,swap,pow_zero,pow_one]
    ring
  · have j : planeSection P p z x + planeSection Q q z y = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro w ⟨_,⟨t,⟨ht,rfl⟩,_⟩,_,⟨s,⟨hs,rfl⟩,_⟩,_⟩
      exact b ⟨mem_image_of_mem p ht,mem_image_of_mem q hs⟩
    rw [j,indicator_of_notMem b]
    simp [Square.diag,Z]

end Matheron.Fibre.Modes.Horizontal
