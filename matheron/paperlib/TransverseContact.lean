import PeriodicContact
import SweepZero
import AutomaticZero

/-! No frequency annihilating the original template can cancel to first
order after a transverse sweep. Work with the two actual supporting faces. -/
open Set MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {J : Set (X × Y)} {T : Set Y} {u : X} {s d a : Y} {w : Y →L[ℝ] ℂ}

omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
private theorem sweep_slice (J : Set (X × Y)) (a : Y) (x : X) :
    sliceAt (sweep J (0,a) 1) x = sweep (sliceAt J x) a 1 := by
  ext z
  change (∃ r ∈ Icc (0:ℝ) 1, (x-r • (0:X),z-r • a) ∈ J) ↔
    ∃ r ∈ Icc (0:ℝ) 1, (x,z-r • a) ∈ J
  simp

omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
private theorem sweep_shift (T : Set Y) (a s : Y) :
    sweep (shifted T s) a 1 = shifted (sweep T a 1) s := by
  ext z
  constructor
  · rintro ⟨r,hr,b,hb,e⟩
    change b-s = z-r • a at e
    refine ⟨z+s,⟨r,hr,?_⟩,add_sub_cancel_right _ _⟩
    rwa [add_sub_right_comm,← e,sub_add_cancel]
  rintro ⟨b,⟨r,hr,hb⟩,rfl⟩
  exact ⟨r,hr,b-r • a,hb,sub_right_comm b _ _⟩

omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem fits.swept (all : fits J T) (a : Y) :
    fits (sweep J (0,a) 1) (sweep T a 1) := by
  intro x hx
  rw [sweep_base] at hx
  obtain ⟨r,hr⟩ := all x hx
  refine ⟨r,?_⟩
  rw [sweep_slice,← sweep_shift]
  rintro z ⟨t,ht,mem⟩
  exact ⟨t,ht,hr mem⟩

omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem tightFace.swept (face : tightFace J T u s) (a : Y) :
    tightFace (sweep J (0,a) 1) (sweep T a 1) u s := by
  intro x hx top
  rw [sweep_base] at hx top
  rw [sweep_slice,face x hx top,sweep_shift]

theorem no_transverse_cancellation (base : Body (Prod.fst '' J))
    (k : IsCompact J) (v : Convex ℝ J) (dim : Module.finrank ℝ Y = 2)
    {y : X} (hy : y ∈ Prod.fst '' J) (full : (interior (sliceAt J y)).Nonempty)
    (kt : IsCompact T) (vt : Convex ℝ T) (o : 0 ∈ T) (two : T.Nontrivial)
    (area : 0 < volume.real (sweep T a 1)) (all : fits J T)
    (plus : tightFace J T u s) (minus : tightFace J T (-u) d)
    (axis : ∀ z ∈ T, w z = 0) : ¬ phaseCancels (sweep J (0,a) 1) u s d w := by
  intro cancel
  have swept : Body (Prod.fst '' sweep J (0,a) 1) := by rwa [sweep_base]
  have zero := cancel.template_zero swept (sweep_compact k _ _) (sweep_compact kt _ _)
    (all.swept a) (plus.swept a) (minus.swept a)
  obtain ⟨nz,period⟩ := period_of_sweep_zero kt vt o area axis zero
  have pos : ∀ z ∈ T, 0 < (Complex.exp (w z)).re := fun z hz => by simp [axis z hz]
  exact no_periodic_pair base k v dim hy full (plus.positive base two pos)
    (minus.positive base two pos) nz period cancel

end Matheron.Boundary
