import TraceCaps
import BoundaryMean

/-! Lebesgue points with respect to boundary length give front means
at almost every regular pole. The level is fixed before differentiation. -/
open Set MeasureTheory Filter Metric Matheron.Surface
open scoped ENNReal Pointwise Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact.Facet
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Axes" => OrthonormalBasis (Fin 2) ℝ X
variable {D : Set X} {p n : X}

open Matheron.Boundary
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "Frame" => (E ≃L[ℝ] (X × Y))
variable {J : Set (X × Y)} {K : Set E} {e : Frame}

/-- A length-null exceptional set can be discarded at singleton
contacts, even when the tested predicate is not known to be measurable. -/
theorem ae_exposed (hd : Body D) {P : X → Prop}
    (good : ∀ᵐ p ∂(μH[1] : Measure X).restrict (frontier D), P p) :
    ∀ᵐ n ∂surface (body hd), ∀ p ∈ D, supportsAt D p n → RegularPole D p n → P p := by
  let μ := (μH[1] : Measure X).restrict (frontier D)
  let : IsFiniteMeasure μ := (boundary_linear_growth hd).1
  rw [ae_iff]
  by_contra nz
  let S := {v : X | ¬ ∀ p ∈ D, supportsAt D p v → RegularPole D p v → P p}
  obtain ⟨O,sub,op,small⟩ := Set.exists_isOpen_lt_of_lt (μ := μ) {p | ¬ P p}
    (surface (body hd) S) ((ae_iff.mp good).trans_lt (pos_iff_ne_zero.mpr nz))
  let C := frontier D \ O
  have cf := hd.compact.of_isClosed_subset isClosed_frontier hd.compact.isClosed.frontier_subset
  have k : IsCompact C := cf.diff op
  let U := {n | hitsLevel D C n}ᶜ
  have incl : S ⊆ U := by
    intro v hv hit
    obtain ⟨z,hz,sz⟩ := hit
    apply hv
    intro p hp sp reg
    have hzD := hd.compact.isClosed.frontier_subset hz.1
    have eq : z = p := reg.1 z hzD (le_antisymm (sp _ hzD) (sz _ hp))
    by_contra no
    apply hz.2
    exact sub (show ¬ P z from eq.symm ▸ no)
  have bd : normalPatch D U ⊆ O ∩ frontier D := by
    intro y hy
    have yf := normalPatch_boundary hy
    refine ⟨?_,yf⟩
    by_contra no
    obtain ⟨_,v,hv,_,peak⟩ := hy
    exact hv ⟨y,⟨yf,no⟩,peak⟩
  have low := measure_mono (μ := surface (body hd)) incl
  rw [surface_length hd (level_closed D k).isOpen_compl] at low
  have up : surface (body hd) S ≤ μ O := by
    unfold μ
    rw [Measure.restrict_apply op.measurableSet]
    exact low.trans (measure_mono bd)
  exact small.not_ge up

private theorem level_rectangle (k : IsCompact J) (cv : Convex ℝ J)
    (hd : Body (Prod.fst '' J)) (A : ArcChart) (shear : A.q = 0)
    (axis : A.e 1 = n) (hp : A.p ∈ Prod.fst '' J) (peak : supportsAt (Prod.fst '' J) A.p n)
    (reg : RegularPole (Prod.fst '' J) A.p n) {b : ℝ} (hb : b < fibreVolume J A.p) :
    ∃ d > (0:ℝ), ∃ η > (0:ℝ), ∀ u : ℝ, |u| ≤ η → (u,d) ∈ A.coords '' volumeLevel J b := by
  have lim : Tendsto (fun t : ℝ => (1-4*t) * fibreVolume J A.p) (𝓝[>] 0)
      (𝓝 (fibreVolume J A.p)) := by
    simpa using (show Continuous (fun t : ℝ => (1-4*t) * fibreVolume J A.p) by
      fun_prop).continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have low : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨t,pt,sm,lo⟩ := (pos.and (low.and (lim.eventually (lt_mem_nhds hb)))).exists
  obtain ⟨h,ph,l,r⟩ := (pos.and ((inward_column hd A shear axis hp peak reg (-1)).and
    (inward_column hd A shear axis hp peak reg 1))).exists
  have take (a : ℝ) (ha : (a,h) ∈ A.coords '' Caps.cap hd n h) :
      (t*a,t*h) ∈ A.coords '' volumeLevel J b := by
    obtain ⟨y,hy,eq⟩ := ha
    obtain ⟨z,hz⟩ : ∃ z, (y,z) ∈ J := by
      obtain ⟨⟨u,z⟩,hz,e⟩ := hy.1
      exact ⟨z,(show u = y from e) ▸ hz⟩
    have H := Tangential.sec4_lower k cv A.p (show (y,z) ∈ J from hz) ⟨pt.le,sm.le⟩
    refine ⟨_,⟨hd.convex hp hy.1 (sub_nonneg.mpr sm.le) pt.le (sub_add_cancel _ _),lo.le.trans H⟩,?_⟩
    obtain ⟨u,v⟩ := Prod.mk.inj eq
    rw [← u,← v]
    ext <;> simp only [ArcChart.coords,ArcChart.abscissa,ArcChart.depth,
      inner_sub_right,inner_add_right,real_inner_smul_right] <;> ring
  refine ⟨t*h,mul_pos pt ph,t*h,mul_pos pt ph,fun u hu => ?_⟩
  refine in_horizontal (A.image_convex (volumeLevel_convex k cv _)) (take _ l) (take _ r) ?_
  rw [neg_one_mul,mul_neg,one_mul,min_eq_left (by linarith [mul_pos pt ph] : -(t*h) ≤ t*h),
    max_eq_right (by linarith [mul_pos pt ph] : -(t*h) ≤ t*h)]
  exact abs_le.mp hu

/-- Exceptional sets can depend on the body and on the chosen frame.
All rational thresholds are handled simultaneously for that body. -/
theorem front_mean_ae (hd : Body D) (hK : Body K) (proj : Prod.fst '' (e '' K) = D) :
    ∀ᵐ n ∂surface (body hd), ‖n‖ = 1 → (∃ p ∈ D, supportsAt D p n ∧ RegularPole D p n) →
      FrontMean K e D n := by
  subst D
  let J := e '' K
  have k : IsCompact J := hK.compact.image e.continuous
  have cv : Convex ℝ J := hK.convex.linear_image e.toLinearEquiv.toLinearMap
  have ae (b : ℚ) : ∀ᵐ v ∂surface (body hd), ∀ p ∈ Prod.fst '' J,
      supportsAt (Prod.fst '' J) p v → RegularPole (Prod.fst '' J) p v →
      p ∈ volumeLevel J b → FullTrace (Prod.fst '' J) (volumeLevel J b) p :=
    ae_exposed hd (boundary_density hd (volumeLevel_compact k _).isClosed)
  filter_upwards [ae_all_iff.mpr ae] with n levels
  rintro unit ⟨p,hp,peak,reg⟩
  obtain ⟨B,hB⟩ := frame_of_normal n unit
  let A : ArcChart := ⟨B,p,0⟩
  refine ⟨p,hp,peak,volume_mean_of_capDensity k hd ?_ ?_⟩
  · intro y hy eq
    apply reg.1 y hy
    refine le_antisymm (peak _ hy) ?_
    rw [eq]
    have le := hd.le_support 0 n hp
    rw [sub_zero] at le
    exact le
  intro b lt
  have tr := levels b p hp peak reg ⟨hp,lt.le⟩
  exact tr.capDensity hd A rfl hB hp peak reg (volumeLevel_convex k cv _)
    (level_rectangle k cv hd A rfl hB hp peak reg lt)

end Matheron.Contact.Facet
