import MeanSupport

open Set Metric MeasureTheory ConvexBody
open scoped Pointwise Classical
noncomputable section
namespace Matheron.Mean
open Fibre.Modes

abbrev Panel := Base × Plane
abbrev Space := (Base × Base) × Plane

def slice {X : Type} (J : Set (X × Plane)) (x : X) := {w : Plane | (x,w) ∈ J}

theorem slices {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
    [(volume : Measure X).IsAddHaarMeasure] {J : Set (X × Plane)} (k : IsCompact J) :
    Integrable (fun x => volume.real (slice J x)) ∧
    volume.real J = ∫ x, volume.real (slice J x) := by
  let f := J.indicator (fun _ => (1 : ℝ))
  have i : Integrable f ((volume : Measure X).prod volume) :=
    (integrable_indicator_iff k.measurableSet).mpr (integrableOn_const k.measure_lt_top.ne)
  have e (x : X) : ∫ w, f (x,w) = volume.real (slice J x) := by
    have m : MeasurableSet (slice J x) :=
      k.measurableSet.preimage (measurable_const.prodMk measurable_id)
    change (∫ w, (slice J x).indicator (fun _ => (1 : ℝ)) w) = _
    rw [integral_indicator m,setIntegral_const,smul_eq_mul,mul_one]
  refine ⟨by simp_rw [← e]; exact i.integral_prod_left,?_⟩
  simp_rw [← e]
  rw [← integral_prod f i,← Measure.volume_eq_prod]
  simp [f,integral_indicator k.measurableSet]

theorem slice_compact {J : Set Panel} (k : IsCompact J) (x : Base) : IsCompact (slice J x) := by
  have h : IsClosed (slice J x) :=
    k.isClosed.preimage (continuous_const.prodMk continuous_id)
  exact (k.image continuous_snd).of_isClosed_subset h fun w hw => ⟨(x,w),hw,rfl⟩

theorem slice_convex {J : Set Panel} (v : Convex ℝ J) (x : Base) : Convex ℝ (slice J x) := by
  intro u hu w hw a b ha hb h
  have l := v (show (x,u) ∈ J from hu) (show (x,w) ∈ J from hw) ha hb h
  change (x,a • u + b • w) ∈ J
  simpa only [Prod.smul_mk,Prod.mk_add_mk,← add_smul,h,one_smul] using l

def grow (J : Set Panel) (T : Set Plane) := J + ({0} ×ˢ T)

theorem slice_grow (J : Set Panel) (T : Set Plane) (x : Base) :
    slice (grow J T) x = slice J x + T := by
  ext w
  constructor
  · rintro ⟨⟨a,u⟩,hu,⟨b,v⟩,⟨hb,hv⟩,e⟩
    change b = 0 at hb
    simp only [hb,Prod.mk_add_mk,add_zero,Prod.mk.injEq] at e
    obtain ⟨rfl,h⟩ := e
    exact ⟨u,hu,v,hv,h⟩
  · rintro ⟨u,hu,v,hv,rfl⟩
    exact ⟨(x,u),hu,(0,v),⟨rfl,hv⟩,by simp⟩

theorem grow_compact {J : Set Panel} {T : Set Plane} (k : IsCompact J) (l : IsCompact T) :
    IsCompact (grow J T) := k.add (isCompact_singleton.prod l)

namespace Sheets
variable (A : Sheets)

def panel : Set Panel := {p | p.1 ∈ A.D ∧ p.2 ∈ A.g p.1}

theorem projection : Prod.fst '' A.panel = A.D := by
  ext x
  constructor
  · rintro ⟨⟨x,u⟩,h,rfl⟩
    exact h.1
  · intro hx
    obtain ⟨w,hw⟩ := (A.g x).nonempty
    exact ⟨(x,w),⟨hx,hw⟩,rfl⟩

theorem row {x : Base} (hx : x ∈ A.D) : slice A.panel x = (A.g x : Set Plane) := by
  ext w
  exact and_iff_right hx

theorem empty {x : Base} (hx : x ∉ A.D) : slice A.panel x = ∅ := by
  ext w
  exact iff_of_false (fun h => hx h.1) id

theorem of_panel {J : Set Panel} (k : IsCompact J) (v : Convex ℝ J)
    (pos : 0 < volume.real (Prod.fst '' J)) : ∃ A : Sheets, A.panel = J := by
  let D := Prod.fst '' J
  have n (x : Base) (hx : x ∈ D) : (slice J x).Nonempty := by
    obtain ⟨⟨x,w⟩,hw,rfl⟩ := hx
    exact ⟨w,hw⟩
  let g := fun x => if h : x ∈ D then
    (⟨slice J x,slice_convex v x,slice_compact k x,n x h⟩ : Figure) else 0
  have eq : {p : Panel | p.1 ∈ D ∧ p.2 ∈ g p.1} = J := by
    ext ⟨x,w⟩
    change (x ∈ D ∧ w ∈ g x) ↔ (x,w) ∈ J
    by_cases hx : x ∈ D
    · simp only [g,dite_eq_left hx,and_iff_right hx]
      rfl
    · exact iff_of_false (fun h => hx h.1) (fun h => hx ⟨(x,w),h,rfl⟩)
  exact ⟨⟨D,k.image continuous_fst,pos,g,fun x hx => dite_eq_right hx,by rwa [eq]⟩,eq⟩

theorem area_integrable : IntegrableOn (fun x => area (A.g x)) A.D := by
  refine (slices (J := A.panel) A.graph).1.integrableOn.congr_fun ?_ A.k.measurableSet
  intro x hx
  change volume.real (slice A.panel x) = _
  rw [A.row hx]
  rfl

end Sheets
end Matheron.Mean
