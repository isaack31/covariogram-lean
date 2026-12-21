import LogChord

/-! Disintegration in orthonormal coordinates. The one-dimensional
Lebesgue measure on each chord agrees with its Euclidean diameter. -/
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {K : Set E} {n : E}

theorem planar_frame (n : E) (hn : ‖n‖ = 1) :
    ∃ (e : OrthonormalBasis (Fin 2) ℝ E) (c : E ≃ᵐ ℝ × ℝ),
      e 1 = n ∧ MeasurePreserving c ∧ ∀ y, c y = (⟪e 0,y⟫,⟪n,y⟫) := by
  obtain ⟨e,he⟩ := frame_of_normal n hn
  have h : MeasurePreserving e.repr.toMeasurableEquiv := e.repr.measurePreserving
  have p := (h.trans (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin 2))).trans (volume_preserving_finTwoArrow ℝ)
  refine ⟨e,_,he,p,fun y => ?_⟩
  change ((e.repr y) 0,(e.repr y) 1) = _
  rw [e.repr_apply_apply,e.repr_apply_apply,he]

private theorem segment_length {S : Set ℝ} (k : IsCompact S) (v : Convex ℝ S) :
    volume.real S = diam S := by
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  have e := eq_Icc_of_connected_compact (v.isConnected h) k
  have le : sInf S ≤ sSup S := nonempty_Icc.mp (show (Icc (sInf S) (sSup S)).Nonempty by rw [← e]; exact h)
  rw [e,Real.volume_real_Icc,Real.diam_Icc le,max_eq_left (sub_nonneg.mpr le)]

theorem slice_length (hK : Body K) (e : OrthonormalBasis (Fin 2) ℝ E)
    (c : E ≃ᵐ ℝ × ℝ) (he : e 1 = n) (hc : ∀ y, c y = (⟪e 0,y⟫,⟪n,y⟫)) (b : ℝ) :
    volume.real {x : ℝ | c.symm (x,b) ∈ K} = chordDiameter K n (supportValue K 0 n-b) := by
  let f (x : ℝ) := c.symm (x,b)
  let S := {x : ℝ | f x ∈ K}
  let T := {y ∈ K | ⟪n,y⟫ = b}
  have coord (x : ℝ) : ⟪e 0,f x⟫ = x ∧ ⟪n,f x⟫ = b := by
    have eq := (hc (f x)).symm.trans (c.apply_symm_apply (x,b))
    exact Prod.mk.inj eq
  have back (y : E) (hy : y ∈ T) : f ⟪e 0,y⟫ = y := by
    apply c.injective
    rw [hc y,show ⟪n,y⟫ = b from hy.2]
    exact c.apply_symm_apply _
  have im : S = (fun y : E => ⟪e 0,y⟫) '' T := by
    ext x
    exact ⟨fun hx => ⟨f x,⟨hx,(coord x).2⟩,(coord x).1⟩,
      by rintro ⟨y,hy,rfl⟩; change f _ ∈ K; rw [back y hy]; exact hy.1⟩
  have k : IsCompact T := hK.compact.inter_right
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
  have v : Convex ℝ T := by
    intro x hx y hy a d ha hd eq
    refine ⟨hK.convex hx.1 hy.1 ha hd eq,?_⟩
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hx.2,hy.2,
      ← add_mul,eq,one_mul]
  have ks : IsCompact S := by rw [im]; exact k.image (continuous_const.inner continuous_id)
  have vs : Convex ℝ S := by rw [im]; exact v.linear_image (innerₛₗ ℝ (e 0))
  have iso : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    let A : ArcChart := ⟨e,0,0⟩
    have d : A.depth (f x) = A.depth (f y) := by
      change ⟪e 1,0-f x⟫ = ⟪e 1,0-f y⟫
      rw [he,inner_sub_right,inner_sub_right,(coord x).2,(coord y).2]
    simpa [Real.dist_eq,A,ArcChart.abscissa,(coord x).1,(coord y).1] using A.dist_on_chord d
  have eq : f '' S = {y ∈ K | supportValue K 0 n - ⟪n,y⟫ = supportValue K 0 n-b} := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx,by rw [(coord x).2]⟩
    · intro hy
      have e' := back y ⟨hy.1,by linarith only [hy.2]⟩
      exact ⟨_,show f ⟪e 0,y⟫ ∈ K by rw [e']; exact hy.1,e'⟩
  change volume.real S = _
  rw [segment_length ks vs,← iso.diam_image,eq]
  rfl

/-- Fubini in normal coordinates, with no regularity assumption on
supporting points. The end faces are ignored only in the depth integral. -/
theorem chord_fubini (hK : Body K) (hn : ‖n‖ = 1) (g : ℝ → ℂ) (cont : Continuous g) :
    (∫ y in K, g (supportValue K 0 n - ⟪n,y⟫)) =
      ∫ t in Ioi (0:ℝ), (chordDiameter K n t:ℂ)*g t := by
  obtain ⟨e,c,he,mp,hc⟩ := planar_frame n hn
  let a := supportValue K 0 n
  let F := K.indicator (fun y => g (a - ⟪n,y⟫))
  let G (t : ℝ) := (chordDiameter K n t:ℂ)*g t
  have int : Integrable F := by
    refine (integrable_indicator_iff hK.compact.measurableSet).mpr ?_
    have co : Continuous (fun y => g (a - ⟪n,y⟫)) := by fun_prop
    exact co.continuousOn.integrableOn_compact hK.compact
  have ps := MeasurePreserving.symm c mp
  have prod : Integrable (F ∘ c.symm) ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact ps.integrable_comp_of_integrable int
  have slice (b : ℝ) : ∫ x, (F ∘ c.symm) (x,b) = G (a-b) := by
    let S := {x : ℝ | c.symm (x,b) ∈ K}
    have ms : MeasurableSet S := hK.compact.measurableSet.preimage
      (c.symm.measurable.comp (measurable_id.prodMk measurable_const))
    have f (x : ℝ) : (F ∘ c.symm) (x,b) = S.indicator (fun _ => g (a-b)) x := by
      have q := (Prod.mk.inj ((hc (c.symm (x,b))).symm.trans (c.apply_symm_apply _))).2
      rw [Function.comp_apply]
      unfold F
      by_cases h : c.symm (x,b) ∈ K
      · rw [indicator_of_mem h,indicator_of_mem (show x ∈ S from h),q]
      · rw [indicator_of_notMem h,indicator_of_notMem (show x ∉ S from h)]
    simp_rw [f]
    rw [integral_indicator ms,setIntegral_const,Complex.real_smul]
    exact congrArg (fun r : ℝ => (r:ℂ) * g (a-b)) (slice_length hK e c he hc b)
  have cut : (Ici (0:ℝ)).indicator G = G := by
    funext t
    by_cases h : t ∈ Ici (0:ℝ)
    · rw [indicator_of_mem h]
    have empty : {y ∈ K | supportValue K 0 n - ⟪n,y⟫ = t} = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      exact h (hy.2 ▸ (level_range hK hy.1 n).1)
    rw [indicator_of_notMem h]
    simp [G,chordDiameter,empty]
  change (∫ y in K, g (a - ⟪n,y⟫)) = ∫ t in Ioi (0:ℝ), G t
  rw [← integral_indicator hK.compact.measurableSet,← ps.integral_comp' F,Measure.volume_eq_prod]
  change (∫ x, (F ∘ c.symm) x ∂(volume.prod volume)) = _
  rw [integral_prod_symm (F ∘ c.symm) prod]
  simp_rw [slice]
  rw [integral_sub_left_eq_self G volume a,← integral_Ici_eq_integral_Ioi,
    ← integral_indicator measurableSet_Ici,cut]

theorem chord_integral_plane (hK : Body K) (hn : ‖n‖ = 1) (w : ℂ) :
    chordIntegral K n w =
      decay w (supportValue K 0 n) * ∫ y in K, Complex.exp (w*⟪n,y⟫) := by
  rw [chordIntegral,← chord_fubini hK hn (decay w) (by unfold decay; fun_prop),← integral_const_mul]
  apply setIntegral_congr_fun hK.compact.measurableSet
  intro y _
  dsimp only [decay]
  rw [← Complex.exp_add,Complex.ofReal_sub]
  congr 1
  ring

end Matheron.Contact
