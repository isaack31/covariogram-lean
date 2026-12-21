import PlanarChords

/-! The diameter is concave on the complete depth interval, including
both supporting faces. The central chord has positive length. -/
open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "E" => EuclideanSpace ℝ (Fin 2)

def normalWidth (K : Set E) (n : E) := supportValue K 0 n + supportValue K 0 (-n)

variable {K : Set E} {n : E}

private def level (K : Set E) (n : E) (t : ℝ) :=
  {y ∈ K | supportValue K 0 n - ⟪n,y⟫ = t}

private theorem level_mix {x y : E} {s t a b : ℝ} (cv : Convex ℝ K)
    (hx : x ∈ level K n s) (hy : y ∈ level K n t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (eq : a+b = 1) :
    a • x + b • y ∈ level K n (a*s+b*t) := by
  refine ⟨cv hx.1 hy.1 ha hb eq,?_⟩
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,← hx.2,← hy.2]
  linear_combination -supportValue K 0 n * eq

theorem level_range (hK : Body K) {y : E} (hy : y ∈ K) (n : E) :
    supportValue K 0 n - ⟪n,y⟫ ∈ Icc 0 (normalWidth K n) := by
  have lo := hK.le_support 0 n hy
  have hi := hK.le_support 0 (-n) hy
  simp only [sub_zero,inner_neg_left] at lo hi
  exact ⟨sub_nonneg.mpr lo,by unfold normalWidth; linarith⟩

private theorem level_exists (hK : Body K) {t : ℝ} (ht : t ∈ Icc 0 (normalWidth K n)) :
    (level K n t).Nonempty := by
  obtain ⟨p,hp,e,_⟩ := hK.max_support 0 n
  obtain ⟨q,hq,f,_⟩ := hK.max_support 0 (-n)
  simp only [sub_zero,inner_neg_left] at e f
  let W := normalWidth K n
  have x : p ∈ level K n 0 := ⟨hp,sub_eq_zero.mpr e⟩
  have y : q ∈ level K n W := ⟨hq,by unfold W normalWidth; linarith⟩
  rcases lt_or_ge 0 W with pos | le
  · have u := (div_le_one pos).mpr ht.2
    have mem := level_mix hK.convex x y (sub_nonneg.mpr u) (div_nonneg ht.1 pos.le)
      (sub_add_cancel _ _)
    rw [mul_zero,zero_add,div_mul_cancel₀ _ pos.ne'] at mem
    exact ⟨_,mem⟩
  · have eq := le_antisymm (ht.2.trans le) ht.1
    rw [eq]
    exact ⟨p,x⟩

theorem full_chord_concave (hK : Body K) (hn : ‖n‖ = 1) :
    ConcaveOn ℝ (Icc 0 (normalWidth K n)) (chordDiameter K n) := by
  obtain ⟨e,he⟩ := frame_of_normal n hn
  let A : ArcChart := ⟨e,0,0⟩
  let f (y : E) := ⟪e 0,y⟫
  have dist_eq {x y : E} {t : ℝ} (hx : x ∈ level K n t) (hy : y ∈ level K n t) :
      dist x y = |f x-f y| := by
    have d : A.depth x = A.depth y := by
      change ⟪e 1,0-x⟫ = ⟪e 1,0-y⟫
      rw [he,inner_sub_right,inner_sub_right]
      linarith only [hx.2,hy.2]
    simpa [f,ArcChart.abscissa,A] using A.dist_on_chord d
  have bd (t : ℝ) {x y : E} (hx : x ∈ level K n t) (hy : y ∈ level K n t) :
      f x-f y ≤ chordDiameter K n t := by
    have b := hK.compact.isBounded.subset (show level K n t ⊆ K from fun _ hy => hy.1)
    exact (le_abs_self _).trans ((dist_eq hx hy).symm.trans_le (dist_le_diam_of_mem b hx hy))
  have ends (t : ℝ) (ht : t ∈ Icc 0 (normalWidth K n)) :
      ∃ x ∈ level K n t, ∃ y ∈ level K n t, chordDiameter K n t = f x-f y := by
    have k : IsCompact (level K n t) := hK.compact.inter_right
      (isClosed_eq (continuous_const.sub (continuous_const.inner continuous_id)) continuous_const)
    have ne := level_exists hK ht
    have ct : Continuous f := continuous_const.inner continuous_id
    obtain ⟨x,hx,maxi⟩ := k.exists_isMaxOn ne ct.continuousOn
    obtain ⟨y,hy,mini⟩ := k.exists_isMinOn ne ct.continuousOn
    refine ⟨x,hx,y,hy,le_antisymm ?_ (bd t hx hy)⟩
    change diam (level K n t) ≤ _
    apply diam_le_of_forall_dist_le (sub_nonneg.mpr (maxi hy))
    intro p hp q hq
    rw [dist_eq hp hq]
    exact abs_le.mpr ⟨by rw [neg_sub]; exact sub_le_sub (mini hp) (maxi hq),
      sub_le_sub (maxi hp) (mini hq)⟩
  refine ⟨convex_Icc _ _,?_⟩
  intro s hs t ht a b ha hb eq
  obtain ⟨x,hx,y,hy,ex⟩ := ends s hs
  obtain ⟨u,hu,v,hv,eu⟩ := ends t ht
  have h := bd _ (level_mix hK.convex hx hu ha hb eq) (level_mix hK.convex hy hv ha hb eq)
  simp only [smul_eq_mul,ex,eu,f,inner_add_right,real_inner_smul_right] at h ⊢
  linarith only [h]

theorem middle_chord (hK : Body K) (hn : ‖n‖ = 1) :
    0 < normalWidth K n ∧ 0 < chordDiameter K n (normalWidth K n/2) := by
  obtain ⟨c,hc⟩ := hK.full
  obtain ⟨ρ,pρ,ins⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp hc)
  let t := supportValue K 0 n - ⟪n,c⟫
  let W := normalWidth K n
  have ht : t ∈ Icc 0 W := level_range hK (interior_subset hc) n
  have depth : ρ ≤ t := by
    have mem : c + ρ • n ∈ K := ins (by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
        Real.norm_of_nonneg pρ.le,hn,mul_one])
    have b := hK.le_support 0 n mem
    rw [sub_zero,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn] at b
    unfold t
    linarith
  obtain ⟨e,he⟩ := frame_of_normal n hn
  have ort : ⟪n,e 0⟫ = 0 := by rw [← he,e.inner_eq_ite]; norm_num
  have eq : dist (c + ρ • e 0) c = ρ := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg pρ.le,e.norm_eq_one,mul_one]
  have pos : 0 < chordDiameter K n t := by
    have bs := hK.compact.isBounded.subset (show level K n t ⊆ K from fun _ hy => hy.1)
    have m : c + ρ • e 0 ∈ level K n t := ⟨ins (mem_closedBall.mpr eq.le),by
      rw [inner_add_right,real_inner_smul_right,ort,mul_zero,add_zero]⟩
    exact (pρ.trans_eq eq.symm).trans_le (dist_le_diam_of_mem bs m
      (show c ∈ level K n t from ⟨interior_subset hc,rfl⟩))
  have ht' : W-t ∈ Icc 0 W := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have q := (full_chord_concave hK hn).2 ht ht' (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul,show 1/2*t+1/2*(W-t)=W/2 by ring] at q
  exact ⟨(pρ.trans_le depth).trans_le ht.2,by
    change 0 < chordDiameter K n (W/2)
    linarith only [pos,q,show 0 ≤ chordDiameter K n (W-t) from diam_nonneg]⟩

theorem chord_outside (hK : Body K) {t : ℝ} (ht : normalWidth K n < t) :
    chordDiameter K n t = 0 := by
  have none : level K n t = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    exact ht.not_ge (hx.2 ▸ (level_range hK hx.1 n).2)
  change diam (level K n t) = 0
  rw [none,diam_empty]

end Matheron.Contact
