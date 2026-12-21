import WallSections
import BoundaryMean
import LevelNormals
import FibreAverage

/-! Continuity of four-dimensional fibre volumes at a regular contact
for a residual set of slopes. No smoothness on a neighbourhood of
the contact or absolute continuity of the normal measure is used. -/
open Set MeasureTheory Filter Metric Module Matheron.Contact Matheron.Liu
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
variable {J : Set (X × Y)} {x : X}

def fibreVolume (J : Set (X × Y)) (y : X) := volume.real (sec4 J y)

def volumeLevel (J : Set (X × Y)) (b : ℝ) :=
  {y ∈ Prod.fst '' J | b ≤ fibreVolume J y}

theorem sec4_upper (k : IsCompact J) (x : X) {b : ℝ} (lt : fibreVolume J x < b) :
    ∀ᶠ y in 𝓝 x, fibreVolume J y < b := by
  filter_upwards [(sec4_excess k x).eventually (gt_mem_nhds (sub_pos.mpr lt))] with y hy
  have add := measureReal_sdiff_add_inter (μ := volume) (sec4_compact k x).measurableSet
    (sec4_compact k y).measure_lt_top.ne
  have sub := measureReal_mono (μ := volume) (inter_subset_right (s := sec4 J y) (t := sec4 J x))
    (sec4_compact k x).measure_lt_top.ne
  unfold fibreVolume at *
  linarith only [hy,add,sub]

theorem volumeLevel_compact (k : IsCompact J) (b : ℝ) : IsCompact (volumeLevel J b) := by
  have closed : IsClosed {y | b ≤ fibreVolume J y} := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [sec4_upper k x (lt_of_not_ge hx)] with y hy using not_le.mpr hy
  exact (k.image continuous_fst).inter_right closed

private theorem inhabited {y : X} (h : y ∈ Prod.fst '' J) : (sec4 J y).Nonempty := by
  obtain ⟨⟨_,z⟩,hz,rfl⟩ := h
  exact ⟨z,hz⟩

theorem volumeLevel_convex (k : IsCompact J) (v : Convex ℝ J) (b : ℝ) :
    Convex ℝ (volumeLevel J b) := by
  intro x hx y hy s t hs ht e
  have cv : Convex ℝ (Prod.fst '' J) := v.linear_image (LinearMap.fst ℝ X Y)
  refine ⟨cv hx.1 hy.1 hs ht e,?_⟩
  let r := (finrank ℝ Y : ℝ)⁻¹
  have pr : 0 < r := by simp [r]
  have sub : s • sec4 J x + t • sec4 J y ⊆ sec4 J (s • x + t • y) := by
    rintro _ ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,rfl⟩
    exact v (show (x,p) ∈ J from hp) (show (y,q) ∈ J from hq) hs ht e
  have fin := (sec4_compact k (s • x + t • y)).measure_lt_top (μ := volume) |>.ne
  have bm := TauCeti.mul_volume_real_rpow_add_mul_volume_real_rpow_le
    (by simp : finrank ℝ Y ≠ 0) (inhabited hx.1) (inhabited hy.1)
    (sec4_compact k y).measurableSet.nullMeasurableSet hs ht (ne_top_of_le_ne_top fin (measure_mono sub))
  by_cases hb : 0 ≤ b
  · apply (Real.rpow_le_rpow_iff hb measureReal_nonneg pr).mp
    have low : b^r = s * b^r + t * b^r := by rw [← add_mul,e,one_mul]
    rw [low]
    exact (add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb hx.2 pr.le) hs)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb hy.2 pr.le) ht)).trans
        (bm.trans (Real.rpow_le_rpow measureReal_nonneg (measureReal_mono sub fin) pr.le))
  exact (le_of_not_ge hb).trans measureReal_nonneg

theorem volumeLevel_normal (k : IsCompact J) (v : Convex ℝ J)
    (hx : x ∈ Prod.fst '' J) {b : ℝ} (lt : b < fibreVolume J x) {u : X}
    (sup : supportsAt (volumeLevel J b) x u) : supportsAt (Prod.fst '' J) x u := by
  intro y hy
  obtain ⟨z,hz⟩ := inhabited hy
  have lim : Tendsto (fun t : ℝ => (1-4*t) * fibreVolume J x) (𝓝[>] 0) (𝓝 (fibreVolume J x)) := by
    simpa using (show Continuous (fun t : ℝ => (1-4*t) * fibreVolume J x) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have sm : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨t,pt,sm,lo⟩ := (pos.and (sm.and (lim.eventually (lt_mem_nhds lt)))).exists
  have cv : Convex ℝ (Prod.fst '' J) := v.linear_image (LinearMap.fst ℝ X Y)
  have both : (1-t) • x + t • y ∈ volumeLevel J b :=
    ⟨cv hx hy (sub_nonneg.mpr sm.le) pt.le (sub_add_cancel _ _),
      lo.le.trans (Tangential.sec4_lower k v x (show (y,z) ∈ J from hz) ⟨pt.le,sm.le⟩)⟩
  have h := sup _ both
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right] at h
  apply le_of_mul_le_mul_left _ pt
  linarith only [h]

/-- Every normal to the projection at the contact spans the same line. -/
def regularContact (D : Set X) (x u : X) :=
  ∀ a ∈ sphere (0:X) 1, supportsAt D x a → ∃ t : ℝ, t ≠ 0 ∧ a = t • u

theorem generic_volume (k : IsCompact J) (v : Convex ℝ J) :
    ∀ᶠ r in residual ℝ, ∀ b : ℝ, b ≠ 0 → ∀ x ∈ Prod.fst '' J,
      regularContact (Prod.fst '' J) x (b • (unit2 0 + r • unit2 1)) →
      ContinuousWithinAt (fibreVolume J) (Prod.fst '' J) x := by
  have every : ∀ᶠ r in residual ℝ, ∀ t : ℚ, ∀ b : ℝ, b ≠ 0 →
      hitsLevel (Prod.fst '' J) (volumeLevel J t) (b • (unit2 0 + r • unit2 1)) →
      ∀ᶠ u in 𝓝 (b • (unit2 0 + r • unit2 1)), hitsLevel (Prod.fst '' J) (volumeLevel J t) u :=
    eventually_countable_forall.mpr fun t => generic_level _ (volumeLevel_compact k (t:ℝ))
  filter_upwards [every] with r hr b nb x hx reg
  apply tendsto_order.mpr
  constructor
  · intro l lt
    obtain ⟨t,lo,hi⟩ := exists_rat_btwn lt
    have mem : x ∈ volumeLevel J t := ⟨hx,hi.le⟩
    have localSet := local_level (D := Prod.fst '' J) (volumeLevel_compact k t)
      (volumeLevel_convex k v t) mem (fun u hu hit => by
        have normal := volumeLevel_normal k v hx hi hit
        obtain ⟨a,na,eq⟩ := reg u hu normal
        rw [← mul_smul] at eq
        subst u
        exact hr t _ (mul_ne_zero na nb) ⟨x,mem,normal⟩)
    filter_upwards [localSet.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y h hy
    exact lo.trans_le (h hy).2
  · exact fun _ h => (sec4_upper k x h).filter_mono nhdsWithin_le_nhds


theorem fibreVolume_bounds (k : IsCompact J) :
    IntegrableOn (fibreVolume J) (Prod.fst '' J) ∧
    ∃ M : ℝ, ∀ y ∈ Prod.fst '' J, ‖fibreVolume J y‖ ≤ M := by
  have one : fibreIntegral J (fun _ => (1:ℝ)) = fibreVolume J := by
    ext1 y
    simp [fibreVolume,fibreIntegral]
  rw [← one]
  exact fibreIntegral_bounds k continuous_const

theorem volume_mean (k : IsCompact J) (hD : Body (Prod.fst '' J)) {u : X}
    (face : ∀ y ∈ Prod.fst '' J, ⟪u,y⟫ = hD.support 0 u → y = x)
    (cf : ContinuousWithinAt (fibreVolume J) (Prod.fst '' J) x) :
    Tendsto (tiltedMean (Prod.fst '' J) u (fibreVolume J)) atTop (𝓝 (fibreVolume J x)) := by
  obtain ⟨iq,M,bound⟩ := fibreVolume_bounds k
  have lim := tilted_complex_limit hD u x face iq.ofReal
    (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt cf) (M := M)
    (fun y hy => by simpa using bound y hy)
  have re := Complex.continuous_re.continuousAt.tendsto.comp lim
  refine re.congr (fun t => ?_)
  change ((∫ y in Prod.fst '' J, (Real.exp ⟪t • u,y⟫ : ℂ) * (fibreVolume J y : ℂ)) /
    (laplace (Prod.fst '' J) (t • u) : ℂ)).re = _
  simp only [← Complex.ofReal_mul,integral_complex_ofReal,← Complex.ofReal_div,Complex.ofReal_re,
    tiltedMean]

theorem generic_volume_mean (k : IsCompact J) (v : Convex ℝ J) (hD : Body (Prod.fst '' J)) :
    ∀ᶠ r in residual ℝ, ∀ b : ℝ, b ≠ 0 → ∀ x ∈ Prod.fst '' J,
      let u := b • (unit2 0 + r • unit2 1)
      (∀ y ∈ Prod.fst '' J, ⟪u,y⟫ = hD.support 0 u → y = x) →
      regularContact (Prod.fst '' J) x u →
      Tendsto (tiltedMean (Prod.fst '' J) u (fibreVolume J)) atTop (𝓝 (fibreVolume J x)) := by
  filter_upwards [generic_volume k v] with r hr b nb x hx u face reg
  exact volume_mean k hD face (hr b nb x hx reg)

end Matheron.Boundary
