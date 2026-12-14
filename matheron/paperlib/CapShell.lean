import CapGeometry

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {K L : Set E}
    {A B : C(E, ℝ)} {p q : E → E → ℝ}

namespace Caps

def shell (hK : Body K) (t : ℝ) :=
  {x : E | x ∈ K ∧ ∃ u : E, ‖u‖ = 1 ∧ depth hK u x ≤ t}

omit [MeasurableSpace E] [BorelSpace E] in
theorem shell_compact (hK : Body K) (t : ℝ) : IsCompact (shell hK t) := by
  let S := (K ×ˢ sphere (0:E) 1) ∩ {p : E × E | depth hK p.2 p.1 ≤ t}
  have c : Continuous (fun p : E × E => depth hK p.2 p.1) :=
    ((hK.support 0).continuous.comp continuous_snd).sub (continuous_snd.inner continuous_fst)
  have hc : IsCompact S := (hK.compact.prod (isCompact_sphere _ _)).inter_right
    (isClosed_le c continuous_const)
  have eq : shell hK t = Prod.fst '' S := by
    ext x
    constructor
    · rintro ⟨hx,u,hu,d⟩
      exact ⟨(x,u),⟨⟨hx,by simpa using hu⟩,d⟩,rfl⟩
    · rintro ⟨⟨y,u⟩,⟨⟨hy,hu⟩,hd⟩,rfl⟩
      exact ⟨hy,u,by simpa using hu,hd⟩
  rw [eq]
  exact hc.image continuous_fst

omit [MeasurableSpace E] [BorelSpace E] in
theorem finite_cover (hK : Body K) {t : ℝ} (ht : 0 < t) :
    ∃ s : Finset E, (∀ u ∈ s, ‖u‖ = 1) ∧
      ∀ x ∈ shell hK t, ∃ u ∈ s, x ∈ cap hK u (2*t) := by
  let U := fun u : sphere (0:E) 1 => {x | depth hK u.val x < 2*t}
  have op (u) : IsOpen (U u) := isOpen_lt
    (continuous_const.sub (innerSL ℝ u.val).continuous) continuous_const
  have cov : shell hK t ⊆ ⋃ u, U u := by
    rintro x ⟨_,u,hu,d⟩
    exact mem_iUnion.mpr ⟨⟨u,by simpa using hu⟩,show depth hK u x < 2*t by linarith⟩
  obtain ⟨s,hs⟩ := (shell_compact hK t).elim_finite_subcover U op cov
  classical
  refine ⟨s.image Subtype.val,?_,fun x hx => ?_⟩
  · intro u hu
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hu
    exact norm_eq_of_mem_sphere v
  obtain ⟨u,hu,l⟩ := mem_iUnion₂.mp (hs hx)
  exact ⟨_,Finset.mem_image_of_mem _ hu,hx.1,(show depth hK u.val x < 2*t from l).le⟩

theorem shell_volume (hK : Body K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → volume.real (shell hK t) ≤ C * t := by
  obtain ⟨p,hp⟩ := hK.full
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  let d := Module.finrank ℝ E
  let V := volume.real K
  have vp : 0 ≤ V := measureReal_nonneg
  refine ⟨((d:ℝ)+1) * V * 2 / r, by positivity,fun t ht => ?_⟩
  rw [show ((d:ℝ)+1) * V * 2 / r * t = (((d:ℝ)+1) * (2*t/r)) * V by ring]
  by_cases small : 2*t < r
  · let a := 1 - 2*t/r
    have ha : 0 ≤ a := sub_nonneg.mpr ((div_lt_one hr).mpr small).le
    have hb' : 0 ≤ 1 - a := by unfold a;simpa using (by positivity : 0 ≤ 2*t/r)
    have sub : shrink p a K ⊆ K := by
      rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact hK.convex (interior_subset hp) hx hb' ha (sub_add_cancel _ _)
    have diff : shell hK t ⊆ K \ shrink p a K := by
      rintro x ⟨hx,u,hu,e⟩
      refine ⟨hx,?_⟩
      rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      have b : r ≤ depth hK u p :=
        (hK.inball_support hr.le hb hu).trans_eq (hK.support_recenter p u)
      change depth hK u ((1-a) • p + a • y) ≤ t at e
      rw [depth_affine _ _ _ _ _ _ (sub_add_cancel _ _)] at e
      have eq : (1-a)*r = 2*t := by unfold a;field_simp;ring
      linarith only [e,eq,ht,mul_le_mul_of_nonneg_left b hb',mul_nonneg ha (depth_nonneg hK u hy)]
    have b := measureReal_mono (μ := volume) diff
      (measure_ne_top_of_subset sdiff_subset hK.compact.measure_lt_top.ne)
    rw [measureReal_sdiff sub (shrink_compact hK.compact p a).measurableSet
      hK.compact.measure_lt_top.ne,shrink_vol _ ha] at b
    rw [← one_sub_mul] at b
    refine b.trans (mul_le_mul_of_nonneg_right ?_ vp)
    have bern : 1 + (d:ℝ) * (-(2*t/r)) ≤ a ^ d :=
      one_add_mul_le_pow (by unfold a at ha;linarith) d
    change 1 - a ^ d ≤ ((d:ℝ)+1) * (2*t/r)
    linarith only [bern,show 0 < 2*t/r by positivity]
  · exact (measureReal_mono (μ := volume) (show shell hK t ⊆ K from fun _ h => h.1)
      hK.compact.measure_lt_top.ne).trans (le_mul_of_one_le_left vp
        (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg d))
          ((one_le_div hr).mpr (le_of_not_gt small))))

end Caps

end Matheron
