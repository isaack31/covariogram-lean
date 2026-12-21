import ArcAngles
import NormalSlopes
import StripLength
import DensePatch

/-! Linear growth of planar boundary length on balls, then differentiation
of the indicator of the complement. The normal cones form a finite open
cover, so no measurability of any choice of supporting frame is needed. -/
open Set MeasureTheory Metric Filter Matheron.Surface TauCeti
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace Matheron.Contact.Facet
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "ONB" => OrthonormalBasis (Fin 2) ℝ X
variable {D F : Set X}

private def flatChart (e : ONB) : ArcChart := ⟨e,0,0⟩

private theorem flat_cover :
    ∃ s : Finset ONB, sphere (0:X) 1 ⊆ ⋃ e ∈ s, (flatChart e).cone 1 := by
  refine (isCompact_sphere (0:X) 1).elim_finite_subcover
    (fun e : ONB => (flatChart e).cone 1) (fun e => (flatChart e).cone_open 1) ?_
  intro v hv
  obtain ⟨e,he⟩ := frame_of_normal v (mem_sphere_zero_iff_norm.mp hv)
  refine mem_iUnion.mpr ⟨e,?_⟩
  rw [← he]
  simp [ArcChart.cone,flatChart,e.inner_eq_ite]

private theorem patch_ball_length (D : Set X) (e : ONB) (p : X) {r : ℝ} (pr : 0 < r) :
    (μH[1] (normalPatch D ((flatChart e).cone 1) ∩ closedBall p r)).toReal ≤ 4*r := by
  let A := flatChart e
  have zero : A.q = 0 := rfl
  have strip : normalPatch D (A.cone 1) = A.strip D (-1) 1 := by
    simpa [zero] using A.normal_strip D one_pos (by rw [zero]; norm_num)
  change (μH[1] (normalPatch D (A.cone 1) ∩ closedBall p r)).toReal ≤ 4*r
  rw [strip]
  let S := A.strip D (-1) 1 ∩ closedBall p r
  let f := A.abscissa
  have inv (y : X) (hy : y ∈ S) (z : X) (hz : z ∈ S) :
      dist y z ≤ 2 * dist (f y) (f z) :=
    (A.strip_dist (s := -1) (t := 1) (by norm_num) (by rw [zero]; norm_num)
      y hy.1 z hz.1).2
  have inj : InjOn f S := by
    intro y hy z hz eq
    have h := inv y hy z hz
    rw [eq,dist_self,mul_zero] at h
    exact dist_le_zero.mp h
  have lip : LipschitzOnWith 2 (Function.invFunOn f S) (f '' S) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
    rw [inj.leftInvOn_invFunOn hy,inj.leftInvOn_invFunOn hz]
    simpa using inv y hy z hz
  have sub : f '' S ⊆ Icc (f p-r) (f p+r) := by
    rintro _ ⟨y,hy,rfl⟩
    have eq := A.dist_sq y p
    rw [zero,zero_mul,sub_zero] at eq
    have le : |A.abscissa y - A.abscissa p| ≤ dist y p := by
      apply (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp
      rw [sq_abs,eq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have b : |f y-f p| ≤ r := le.trans (mem_closedBall.mp hy.2)
    exact ⟨by linarith [(abs_le.mp b).1],by linarith [(abs_le.mp b).2]⟩
  have small := lip.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [inj.leftInvOn_invFunOn.image_image,hausdorffMeasure_real] at small
  norm_num [ENNReal.rpow_one] at small
  have b : μH[1] S ≤ (2 : ℝ≥0∞) * ENNReal.ofReal (2*r) := by
    refine small.trans (mul_le_mul_of_nonneg_left ?_ bot_le)
    exact (measure_mono sub).trans_eq (by rw [Real.volume_Icc]; congr 1; ring)
  have a := ENNReal.toReal_mono (by finiteness) b
  norm_num [ENNReal.toReal_mul,ENNReal.toReal_ofReal pr.le] at a
  change (μH[1] S).toReal ≤ 4*r
  linarith only [a]

theorem boundary_linear_growth (hd : Body D) :
    let μ := (μH[1] : Measure X).restrict (frontier D)
    IsFiniteMeasure μ ∧ ∃ C : ℝ, 0 < C ∧ ∀ p : X, ∀ r > (0:ℝ),
      μ.real (closedBall p r) ≤ C*r := by
  classical
  intro μ
  obtain ⟨B⟩ := boundary_frame (by decide : 1 ≤ 2) hd
  have ar := B.area (by decide : 2 ≤ 2)
  change B.law.map B.point = (μHE[1] : Measure X).restrict (frontier D) at ar
  rw [Measure.euclideanHausdorffMeasure_one] at ar
  change B.law.map B.point = μ at ar
  let : IsFiniteMeasure μ := ar ▸ B.law.isFiniteMeasure_map B.point
  obtain ⟨s,hs⟩ := flat_cover
  let T (e : ONB) := normalPatch D ((flatChart e).cone 1)
  have mt (e : ONB) : MeasurableSet (T e) :=
    normalPatch_measurable hd.compact ((flatChart e).cone_open 1)
  have ms : MeasurableSet (⋃ e ∈ s, T e) :=
    MeasurableSet.biUnion s.countable_toSet (fun e _ => mt e)
  have cov : ∀ᵐ x ∂μ, x ∈ ⋃ e ∈ s, T e := by
    rw [← ar]
    apply (ae_map_iff B.point.continuous.aemeasurable ms).mpr
    filter_upwards [B.contact] with u hu
    obtain ⟨e,he,hv⟩ := mem_iUnion₂.mp (hs (B.normal u).property)
    refine mem_iUnion₂.mpr ⟨e,he,B.inside u,(B.normal u).val,hv,
      mem_sphere_zero_iff_norm.mp (B.normal u).property,?_⟩
    intro y hy
    rw [real_inner_comm (B.point u) (B.normal u).val,hu]
    change _ ≤ supportValue D 0 (B.normal u).val
    simpa only [sub_zero] using hd.le_support 0 (B.normal u).val hy
  refine ⟨inferInstance,4*(s.card:ℝ)+1,by positivity,?_⟩
  intro p r pr
  let U (e : ONB) := T e ∩ closedBall p r
  have b : μ (closedBall p r) ≤ μ (⋃ e ∈ s, U e) := by
    apply measure_mono_ae
    filter_upwards [cov] with x hx
    intro h
    obtain ⟨e,he,ht⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨e,he,ht,h⟩
  calc
    μ.real (closedBall p r) ≤ μ.real (⋃ e ∈ s, U e) :=
      ENNReal.toReal_mono (measure_ne_top μ _) b
    _ ≤ ∑ e ∈ s, μ.real (U e) := measureReal_biUnion_finset_le s U
    _ ≤ ∑ _e ∈ s, 4*r := by
      apply Finset.sum_le_sum
      intro e _
      have inc : U e ⊆ frontier D := fun _ hx => normalPatch_boundary hx.1
      change ((μH[1] : Measure X).restrict (frontier D)).real (U e) ≤ 4*r
      rw [measureReal_restrict_apply' isClosed_frontier.measurableSet,
        inter_eq_self_of_subset_left inc]
      exact patch_ball_length D e p pr
    _ ≤ (4*(s.card:ℝ)+1)*r := by
      rw [Finset.sum_const,nsmul_eq_mul]
      linarith only [pr]

theorem boundary_density (hd : Body D) (hf : IsClosed F) :
    ∀ᵐ p ∂(μH[1] : Measure X).restrict (frontier D), p ∈ F →
      ∀ ε > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
        (μH[1] ((frontier D \ F) ∩ closedBall p r)).toReal ≤ ε*r := by
  let μ := (μH[1] : Measure X).restrict (frontier D)
  obtain ⟨fin,C,pc,bd⟩ := boundary_linear_growth hd
  let : IsFiniteMeasure μ := fin
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet μ
    hf.isOpen_compl.measurableSet] with p lim
  intro hp ε pe
  rw [indicator_of_notMem (show p ∉ Fᶜ from notMem_compl_iff.mpr hp)] at lim
  have t : Tendsto (fun r => μ.real (Fᶜ ∩ closedBall p r) / μ.real (closedBall p r))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def,measureReal_def,ENNReal.toReal_div,ENNReal.toReal_zero] using
      ((ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ∞)).comp lim)
  filter_upwards [self_mem_nhdsWithin,t.eventually (gt_mem_nhds (div_pos pe pc))]
    with r hr h
  have pr : 0 < r := hr
  have eq : μ.real (Fᶜ ∩ closedBall p r) =
      (μH[1] ((frontier D \ F) ∩ closedBall p r)).toReal := by
    unfold μ
    rw [measureReal_restrict_apply' isClosed_frontier.measurableSet,measureReal_def,
      show (Fᶜ ∩ closedBall p r) ∩ frontier D = (frontier D \ F) ∩ closedBall p r
        by ext x; simp only [mem_inter_iff,mem_compl_iff,Set.mem_sdiff]; tauto]
  rw [← eq]
  have small : μ.real (Fᶜ ∩ closedBall p r) ≤ (ε/C)*μ.real (closedBall p r) := by
    rcases (measureReal_nonneg (μ := μ) (s := closedBall p r)).eq_or_lt with z|pos
    · have low := measureReal_mono (μ := μ)
        (show Fᶜ ∩ closedBall p r ⊆ closedBall p r from inter_subset_right)
        (measure_ne_top μ _)
      rw [← z,mul_zero]
      exact low.trans_eq z.symm
    exact ((div_lt_iff₀ pos).mp h).le
  exact small.trans ((mul_le_mul_of_nonneg_left (bd p r pr) (div_pos pe pc).le).trans_eq
    (by rw [← mul_assoc,div_mul_cancel₀ _ pc.ne']))

end Matheron.Contact.Facet
