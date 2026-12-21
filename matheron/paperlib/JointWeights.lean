import DoubleMean
import JointChart

/-! The two horizontal coordinates remain independent after slicing.
The vertical exponential is retained on the actual sum of sections. -/

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)

open Matheron.Boundary
local notation "T" => ((X × X) × X)
variable {I J : Set (X × X)} {u v w : X}

abbrev base (I : Set (X × X)) := Prod.fst '' I

def sectionValue (I J : Set (X × X)) (w : X) (r : X × X) :=
  laplace (sliceAt I r.1 + sliceAt J r.2) w

theorem mem_joint (I J : Set (X × X)) (r : X × X) (z : X) :
    (r,z) ∈ jointBody I J ↔ z ∈ sliceAt I r.1 + sliceAt J r.2 := by
  rcases r with ⟨x,y⟩
  constructor
  · rintro ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨h,h'⟩,e⟩
    change ((a,c),d+b) = ((x,y),z) at e
    simp only [Prod.mk.injEq] at e
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := e
    exact ⟨b,h,d,h',add_comm _ _⟩
  rintro ⟨b,hb,d,hd,rfl⟩
  exact ⟨((x,b),(y,d)),⟨hb,hd⟩,by simp [add_comm]⟩

def total (a b w : X) (z : T) := weight a z.1.1 * weight b z.1.2 * weight w z.2

theorem weighted_fubini (k : IsCompact I) (l : IsCompact J) (a b w : X) :
    IntegrableOn (fun r : X × X => weight a r.1 * weight b r.2 * sectionValue I J w r)
      (base I ×ˢ base J) ∧
    (∫ z in jointBody I J, total a b w z) =
      ∫ r in base I ×ˢ base J, weight a r.1 * weight b r.2 * sectionValue I J w r := by
  let C := jointBody I J
  have hc : IsCompact C := jointBody_compact k l
  have cont : Continuous (total a b w) := by unfold total weight; fun_prop
  have int : Integrable (C.indicator (total a b w))
      ((volume : Measure (X × X)).prod volume) :=
    (integrable_indicator_iff hc.measurableSet).mpr (cont.continuousOn.integrableOn_compact hc)
  let g (r : X × X) := ∫ z : X, C.indicator (total a b w) (r,z)
  have eq (r : X × X) : g r = weight a r.1 * weight b r.2 * sectionValue I J w r := by
    rw [sectionValue,laplace,← integral_indicator
      ((sliceAt_compact k _).add (sliceAt_compact l _)).measurableSet,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : (r,z) ∈ C
    · rw [indicator_of_mem hz,indicator_of_mem ((mem_joint I J r z).mp hz)]
      rfl
    rw [indicator_of_notMem hz,indicator_of_notMem (mt (mem_joint I J r z).mpr hz),mul_zero]
  simp_rw [← eq]
  refine ⟨int.integral_prod_left.integrableOn,?_⟩
  have ms := (k.image continuous_fst).measurableSet.prod (l.image continuous_fst).measurableSet
  rw [Measure.volume_eq_prod (X × X) X,← integral_indicator hc.measurableSet,integral_prod _ int,
    ← integral_indicator ms]
  apply integral_congr_ae
  filter_upwards with r
  change g r = (base I ×ˢ base J).indicator g r
  by_cases hr : r ∈ base I ×ˢ base J
  · rw [indicator_of_mem hr]
  have no (z : X) : (r,z) ∉ C := by
    intro hz
    obtain ⟨b,hb,d,hd,_⟩ := (mem_joint I J r z).mp hz
    exact hr ⟨⟨(r.1,b),hb,rfl⟩,⟨(r.2,d),hd,rfl⟩⟩
  rw [indicator_of_notMem hr]
  simp [g,no]

theorem section_bound (k : IsCompact I) (l : IsCompact J) (w : X) :
    ∃ B : ℝ, 0 < B ∧ ∀ x y, |sectionValue I J w (x,y)| ≤ B := by
  let S := (Prod.snd '' I) + (Prod.snd '' J)
  have ks : IsCompact S := (k.image continuous_snd).add (l.image continuous_snd)
  have h : Continuous (weight w) := by unfold weight; fun_prop
  refine ⟨|laplace S w|+1,by positivity,fun x y => ?_⟩
  have sub : sliceAt I x + sliceAt J y ⊆ S := by
    rintro z ⟨p,hp,q,hq,rfl⟩
    exact ⟨p,⟨(x,p),hp,rfl⟩,q,⟨(y,q),hq,rfl⟩,rfl⟩
  have up : laplace (sliceAt I x + sliceAt J y) w ≤ laplace S w :=
    setIntegral_mono_set (h.continuousOn.integrableOn_compact ks)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le) (Eventually.of_forall sub)
  have nn : 0 ≤ sectionValue I J w (x,y) := integral_nonneg (fun _ => (Real.exp_pos _).le)
  rw [abs_of_nonneg nn]
  exact up.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

end Matheron.DoubleTilt
