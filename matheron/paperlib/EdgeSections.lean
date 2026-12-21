import FaceLayer
import FibreIntegral
import FaceDecay

/-! Vertical chord endpoints in a planar chart. Off an extremal horizontal
face, their pushforwards are absolutely continuous. -/
open Set MeasureTheory Filter Matheron.Fibre
open scoped ENNReal Pointwise Topology
noncomputable section
namespace Matheron.DoubleTilt.Turn.Edge

variable {S : Set (ℝ × ℝ)} {D : Set ℝ} {a b : ℝ → ℝ} {h H m : ℝ}

/-- The sign distinguishes upper and lower endpoints. -/
structure EndAt (S : Set (ℝ × ℝ)) (D : Set ℝ) (a : ℝ → ℝ) (h s : ℝ) : Prop where
  sign : s = 1 ∨ s = -1
  proj : D = Prod.fst '' S
  base : ∃ p, (p,h) ∈ S
  order : ∀ t y : ℝ, (y,t) ∈ S → 0 ≤ s*(t-h)
  mem : ∀ y ∈ D, (y,a y) ∈ S
  best : ∀ t y : ℝ, (y,t) ∈ S → s*(a y-h) ≤ s*(t-h)
  outside : ∀ y ∉ D, a y = 0

variable {s : ℝ}

private theorem swapped (y t : ℝ) : (t,y) ∈ Prod.swap '' S ↔ (y,t) ∈ S := by
  constructor
  · rintro ⟨x,hx,h⟩
    simpa using (show Prod.swap (t,y) ∈ S by rw [← h,Prod.swap_swap]; exact hx)
  exact fun h => ⟨(y,t),h,rfl⟩

private theorem EndAt.swap (A : EndAt S D a h s) :
    Matheron.Contact.Facet.EndAt (Prod.swap '' S) D a h s := by
  obtain ⟨p,hp⟩ := A.base
  refine ⟨A.sign,?_,⟨p,(swapped _ _).mpr hp⟩,fun t y ht => A.order t y ((swapped _ _).mp ht),
    fun y hy => (swapped _ _).mpr (A.mem y hy),fun t y ht => A.best t y ((swapped _ _).mp ht),
    A.outside⟩
  rw [A.proj,image_image]
  rfl

theorem EndAt.meas (A : EndAt S D a h s) (k : IsCompact S) : Measurable a :=
  A.swap.meas (k.image continuous_swap)

theorem EndAt.ac (A : EndAt S D a h s) (k : IsCompact S) (cv : Convex ℝ S) (H : ℝ) :
    (volume.restrict (D \ {y | (y,h) ∈ S})).map (fun y => a y - H) ≪ volume := by
  have hc : Convex ℝ (Prod.swap '' S) :=
    cv.linear_image (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap
  simpa only [swapped] using A.swap.ac (k.image continuous_swap) hc H

theorem endpoints (k : IsCompact S) (lo : ∃ p, (p,m) ∈ S)
    (hi : ∃ p, (p,H) ∈ S) (span : ∀ x t, (x,t) ∈ S → t ∈ Icc m H) :
    ∃ a b : ℝ → ℝ, EndAt S (Prod.fst '' S) a m 1 ∧ EndAt S (Prod.fst '' S) b H (-1) := by
  have ne (x) (hx : x ∈ Prod.fst '' S) : (slice S x).Nonempty := by
    obtain ⟨⟨x,t⟩,ht,rfl⟩ := hx
    exact ⟨t,ht⟩
  have empty (x) (hx : x ∉ Prod.fst '' S) : slice S x = ∅ :=
    eq_empty_of_forall_notMem fun t ht => hx ⟨(x,t),ht,rfl⟩
  refine ⟨fun x => sInf (slice S x),fun x => sSup (slice S x),⟨.inl rfl,rfl,lo,?_,?_,?_,?_⟩,
    ⟨.inr rfl,rfl,hi,?_,?_,?_,?_⟩⟩
  · intro t x ht
    simpa using sub_nonneg.mpr (span _ _ ht).1
  · exact fun x hx => (slice_compact k x).sInf_mem (ne _ hx)
  · intro t x ht
    simpa using csInf_le (slice_compact k x).bddBelow (show t ∈ slice S x from ht)
  · intro x hx
    simp [empty x hx]
  · intro t x ht
    simp [(span x t ht).2]
  · exact fun x hx => (slice_compact k x).sSup_mem (ne _ hx)
  · intro t x ht
    linarith [le_csSup (slice_compact k x).bddAbove (show t ∈ slice S x from ht)]
  intro x hx
  simp [empty x hx]

/-- Integrating first along each vertical chord keeps both faces, even
when some of the chords are points. -/
theorem vertical (k : IsCompact S) (cv : Convex ℝ S)
    (A : EndAt S D a m 1) (B : EndAt S D b H (-1)) (u : ℝ →L[ℝ] ℂ) (w : ℂ) :
    w * Z S u w =
      ∫ x in D, Complex.exp (u x) *
        (Complex.exp (w * (b x : ℂ)) - Complex.exp (w * (a x : ℂ))) := by
  by_cases hz : w = 0
  · simp [hz]
  have md : MeasurableSet D := by rw [A.proj]; exact (k.image continuous_fst).measurableSet
  rw [(separate k u w).2,← integral_const_mul,← integral_indicator md]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ D
  · have le : a x ≤ b x := by simpa using A.best _ _ (B.mem _ hx)
    have eq : slice S x = Icc (a x) (b x) := by
      ext t
      constructor
      · intro ht
        exact ⟨by simpa using A.best t x ht,by linarith [B.best t x ht]⟩
      exact fun ht => (slice_convex cv x).ordConnected.out
        (x := a x) (y := b x) (A.mem _ hx) (B.mem _ hx) ht
    rw [indicator_of_mem hx,weight,eq,interval_moment hz le,mul_left_comm w,
      mul_div_cancel₀ _ hz]
  have empty : slice S x = ∅ := by
    refine eq_empty_of_forall_notMem fun t ht => hx ?_
    rw [A.proj]
    exact ⟨(x,t),ht,rfl⟩
  rw [indicator_of_notMem hx]
  simp [weight,empty,moment]

end Matheron.DoubleTilt.Turn.Edge
