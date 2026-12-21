import SlopeStrip
import MassComparison

/-! Convex support functions along the two pencils. The inner end of
the supporting face at a moving slope is used on either half-line. -/
open Set MeasureTheory Filter Metric Matheron.Surface
open scoped ENNReal Pointwise Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact.Facet
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Axes" => OrthonormalBasis (Fin 2) ℝ X
variable {D : Set X} {p n : X}

open Matheron.Boundary
variable {b : Axes} {x y : ℝ}

def supportTrace (D : Set X) (p : X) (b : Axes) (s : ℝ) :=
  supportValue D p (slopeDir b s)

theorem trace_attained (hd : Body D) {u : X} (hu : u ∈ D)
    (peak : supportsAt D u (slopeDir b x)) :
    supportTrace D p b x = ⟪slopeDir b x,u-p⟫ := by
  refine le_antisymm ?_ (hd.le_support p _ hu)
  obtain ⟨v,hv,eq,_⟩ := hd.max_support p (slopeDir b x)
  rw [supportTrace,eq,inner_sub_right,inner_sub_right]
  exact sub_le_sub (peak _ hv) le_rfl

private theorem point_of_support {m : ℝ}
    (h : SupportsAt ((slopeFrame b p).coords '' D) m y) :
    ∃ z ∈ D, (slopeFrame b p).abscissa z = m ∧ supportsAt D z (slopeDir b y) := by
  obtain ⟨w,⟨z,hz,eq⟩,sup⟩ := h
  obtain ⟨a,d⟩ := Prod.mk.inj eq
  refine ⟨z,hz,a,fun u hu => ?_⟩
  have hh := sup _ (mem_image_of_mem (slopeFrame b p).coords hu)
  change y * (slopeFrame b p).abscissa u - (slopeFrame b p).depth u ≤ y * m - w at hh
  rw [← a,← d,slope_value,slope_value,inner_sub_right,inner_sub_right] at hh
  exact (sub_le_sub_iff_right _).mp hh

private theorem line_of_support (hd : Body D) {m t d : ℝ}
    (h : SupportsAt ((slopeFrame b p).coords '' D) m (x+t*d)) :
    LowerLine (fun r => supportTrace D p b (x+r*d)) t (d*m) := by
  obtain ⟨u,hu,em,peak⟩ := point_of_support h
  intro r
  have l := hd.le_support p (slopeDir b (x+r*d)) hu
  dsimp only
  rw [trace_attained (p := p) hd hu peak,← em,slope_x]
  unfold supportTrace
  simp only [slopeDir,inner_add_left,real_inner_smul_left] at *
  linarith only [l]

private theorem at_origin (hp : p ∈ D) (peak : supportsAt D p (slopeDir b x))
    (unique : ∀ z ∈ D, supportsAt D z (slopeDir b x) → z = p) :
    SupportsAt ((slopeFrame b p).coords '' D) 0 x ∧
    ∀ w, SupportsAt ((slopeFrame b p).coords '' D) w x → w = 0 := by
  constructor
  · refine ⟨0,⟨_,hp,(slopeFrame b p).origin⟩,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    change x * (slopeFrame b p).abscissa z - (slopeFrame b p).depth z ≤ x * 0 - 0
    rw [slope_value,inner_sub_right,mul_zero,sub_zero]
    exact sub_nonpos.mpr (peak _ hz)
  intro w hw
  obtain ⟨z,hz,a,top⟩ := point_of_support hw
  simpa only [unique _ hz top,slope_x,sub_self,inner_zero_right] using a.symm

theorem slope_control (hd : Body D) (hp : p ∈ D) (peak : supportsAt D p (slopeDir b x))
    (unique : ∀ z ∈ D, supportsAt D z (slopeDir b x) → z = p) :
    SlopeControl (chartMass (surface (body hd)) b) (supportTrace D p b) (ArcChart.scale x) x := by
  let A := slopeFrame b p
  have zero : A.q = 0 := rfl
  obtain ⟨top,one⟩ := at_origin hp peak unique
  intro δ ep d dd t ht
  have diff : |t*d| ≤ δ := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans dd
  have band := abs_le.mp diff
  obtain ⟨u,v,l,r,ext⟩ := extreme_supports (hd.compact.image A.continuous_coords)
    ⟨_,mem_image_of_mem A.coords hp⟩ (x+t*d)
  rcases lt_trichotomy x (x+t*d) with lt|eq|gt
  · have pd := pos_of_mul_pos_right (show 0 < t*d by linarith) ht.1
    have pu := le_of_not_gt fun h => lt.not_ge (l.ordered top h)
    refine ⟨d*u,line_of_support hd l,mul_nonneg pd.le pu,?_⟩
    have near : ∀ s ∈ Ioo x (x+t*d), |s-x| ≤ δ :=
      fun _ h => abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
    have e := ArcChart.sharp_strip hd.compact hd.convex zero ep near lt top l
      (fun w h => (one w h).le) (fun w h => (ext w h).1)
    rw [sub_zero] at e
    simp only [gapMass,Ioo_eq_empty_of_le lt.le,measure_empty,ENNReal.toReal_zero,add_zero,
      abs_of_pos pd,measureReal_def,chart_strip hd b p]
    dsimp [A] at e
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left e.1 pd.le],
      by linarith only [mul_le_mul_of_nonneg_left e.2 pd.le]⟩
  · refine ⟨0,?_,le_rfl,?_⟩
    · simpa only [mul_zero] using line_of_support (d := d) (t := t) hd
        (show SupportsAt (A.coords '' D) 0 (x+t*d) from eq ▸ top)
    · rw [← eq]
      simp [gapMass]
  · have nd : d < 0 := by
      by_contra! h
      linarith [mul_nonneg ht.1 h]
    have nv := le_of_not_gt fun h => gt.not_ge (top.ordered r h)
    refine ⟨d*v,line_of_support hd r,mul_nonneg_of_nonpos_of_nonpos nd.le nv,?_⟩
    have near : ∀ s ∈ Ioo (x+t*d) x, |s-x| ≤ δ :=
      fun _ h => abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
    have e := ArcChart.sharp_strip hd.compact hd.convex zero ep near gt r top
      (fun w h => (ext w h).2) (fun w h => (one w h).ge)
    simp only [gapMass,Ioo_eq_empty_of_le gt.le,measure_empty,ENNReal.toReal_zero,zero_add,
      abs_of_neg nd,measureReal_def,chart_strip hd b p]
    dsimp [A] at e
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left e.1 (neg_nonneg.mpr nd.le)],
      by linarith only [mul_le_mul_of_nonneg_left e.2 (neg_nonneg.mpr nd.le)]⟩

end Matheron.Contact.Facet
