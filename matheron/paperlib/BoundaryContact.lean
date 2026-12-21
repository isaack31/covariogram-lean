import BoundaryMean

/-! On bounded windows the interpolation also implies uniform approach
to the contact. The remaining one-dimensional input is at the boundary. -/
open Set MeasureTheory Real Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact.Tangential
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)

variable {K : Set (X × Y)} {γ : ℝ → X} {w : ℕ → ℝ} {P : ℕ → Base → X} {D : ℕ → Set Base}

theorem Interpolates.nearby (geom : Interpolates K γ w P D) (k : IsCompact K)
    (cg : ContinuousAt γ 0) (thin : Tendsto w atTop (𝓝[>] 0))
    (M : ℝ) (hm : 0 < M) (V : Set X) (hv : V ∈ 𝓝 (γ 0)) :
    ∀ᶠ j in atTop, ∀ z ∈ box M ∩ D j, P j z ∈ V := by
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp hv
  obtain ⟨δ,pd,small⟩ := Metric.continuousAt_iff.mp cg (ε/2) (by positivity)
  obtain ⟨B,hB⟩ := k.exists_bound_of_continuousOn
    (show ContinuousOn (fun p : X × Y => p.1 - γ 0) K from
      (continuous_fst.sub continuous_const).continuousOn)
  have size : Tendsto (fun j => 2*M*w j) atTop (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_iff.mp thin).1.const_mul (2*M)
  have pos : ∀ᶠ j in atTop, 0 < w j := (tendsto_nhdsWithin_iff.mp thin).2
  filter_upwards [pos,size.eventually (gt_mem_nhds pd),
    geom M hm (ε/2/(|B|+1)) (by positivity)] with j pj sj loc
  obtain ⟨s,_,shift,h⟩ := loc
  intro z hz
  obtain ⟨y,v,t,hy,pt,lt,eq⟩ := h z hz
  have rad : dist (w j*z.1+s z.2) 0 < δ := by
    rw [Real.dist_eq,sub_zero]
    refine lt_of_le_of_lt ((abs_add_le _ _).trans ?_) sj
    rw [abs_mul,abs_of_pos pj]
    exact (add_le_add (mul_le_mul_of_nonneg_left (abs_le.mpr hz.1.1) pj.le)
      (shift _ hz.1.2)).trans (le_of_eq (by ring))
  have a := small rad
  rw [dist_eq_norm] at a
  have d : ‖y - γ 0‖ ≤ |B|+1 := (hB _ hy).trans
    ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))
  have b := (mul_le_mul_of_nonneg_left d pt.1).trans ((le_div_iff₀ (by positivity)).mp lt)
  apply sub
  rw [Metric.mem_ball,dist_eq_norm,eq]
  have e (x : X) : (1-t) • x + t • y - γ 0 = (1-t) • (x-γ 0) + t • (y-γ 0) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,sub_add_cancel,one_smul]
  rw [e]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr pt.2),Real.norm_of_nonneg pt.1]
  linarith only [a,b,mul_nonneg pt.1 (norm_nonneg (γ (w j*z.1+s z.2) - γ 0))]

theorem SectionLimit.of_boundary (k : IsCompact K) (cv : Convex ℝ K)
    (cg : ContinuousAt γ 0) (h : BoundaryMean (boundaryError K (γ 0) γ))
    (thin : Tendsto w atTop (𝓝[>] 0)) (mp : ∀ j, Measurable (P j))
    {d : ChordSides} (chords : RegionLimit (projection K P) d)
    (geom : Interpolates K γ w P (projection K P))
    {g : Y → ℂ} (weight : Continuous g) {u : Field} (cu : ∀ i, Continuous (u i))
    (small : ∀ y, ∀ M > 0, ∀ δ > 0, ∀ᶠ i in near y, ∀ z ∈ box M, ‖u i z - 1‖ ≤ δ) :
    SectionLimit d (fun i z => u i z * ∫ v in sec4 K (P i.1 z), g v)
      (∫ v in sec4 K (γ 0), g v) :=
  SectionLimit.of_fibres k (γ 0) weight mp chords (geom.nearby k cg thin)
    (deficit_of_boundary k cv (γ 0) h thin mp chords.1 geom) cu small

end Matheron.Contact.Tangential
