import CapFaces

/-! Move the normal from an equal support value towards a strict
separating direction. At the last coincidence of supports, the forward
endpoint of the second face is in the closure of the symmetric difference. -/

open MeasureTheory Set Filter Metric FormalMultilinearSeries
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Matheron.SignedCaps
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A B C D F : Set E} {u v w x : E} {h : ℝ}

private theorem last_zero {g : ℝ → ℝ} (cg : Continuous g) (zero : g 0 = 0)
    (pos : ∀ᶠ t in atTop, 0 < g t) :
    ∃ t, 0 ≤ t ∧ g t = 0 ∧ ∀ s, t < s → 0 < g s := by
  obtain ⟨T,pt,good⟩ := (eventually_atTop.1 (pos.and (eventually_ge_atTop (0 : ℝ)))).imp
    (fun T h => And.intro (h T le_rfl).2 (fun t ht => (h t ht).1))
  let S := Icc 0 T ∩ {t | g t = 0}
  have k : IsCompact S := isCompact_Icc.inter_right (isClosed_eq cg continuous_const)
  obtain ⟨t,⟨⟨ht,_⟩,eq⟩,mx⟩ := k.exists_isMaxOn (f := id)
    ⟨0,⟨le_rfl,pt⟩,zero⟩ continuous_id.continuousOn
  refine ⟨t,ht,eq,fun s hs => ?_⟩
  by_contra! h
  have st : s ≤ T := le_of_not_ge (fun e => (good s e).not_ge h)
  obtain ⟨r,⟨sr,rt⟩,er⟩ := intermediate_value_Icc st cg.continuousOn
    (show (0:ℝ) ∈ Icc (g s) (g T) from ⟨h,(good T le_rfl).le⟩)
  exact (hs.trans_le sr).not_ge (mx (show r ∈ S from ⟨⟨ht.trans (hs.le.trans sr),rt⟩,er⟩))

theorem turn (a : Body A) (c : Body C) (eq : H A u = H C u)
    (xa : x ∈ A) (sep : H C v < ⟪v,x⟫) :
    ∃ t : ℝ, 0 ≤ t ∧ H A (u+t • v) = H C (u+t • v) ∧
      ∀ s : ℝ, 0 < s → H C (u+t • v+s • v) < H A (u+t • v+s • v) := by
  let g (t : ℝ) := H A (u+t • v) - H C (u+t • v)
  have path : Continuous (fun t : ℝ => u + t • v) := by fun_prop
  have cg : Continuous g := ((a.continuous_support 0).comp path).sub
    ((c.continuous_support 0).comp path)
  have pos : ∀ᶠ t in atTop, 0 < g t := by
    filter_upwards [eventually_gt_atTop ((H C u - ⟪u,x⟫)/(⟪v,x⟫ - H C v)),
      eventually_ge_atTop 0] with t large pt
    have e := (div_lt_iff₀ (sub_pos.mpr sep)).mp large
    obtain ⟨y,hy,my⟩ := attain c (u+t • v)
    have l := leH a (u+t • v) xa
    rw [inner_add_left,real_inner_smul_left] at l my
    apply sub_pos.mpr
    rw [my]
    linarith only [e,l,leH c u hy,mul_le_mul_of_nonneg_left (leH c v hy) pt]
  obtain ⟨t,ht,e,p⟩ := last_zero cg (by simp [g,eq]) pos
  refine ⟨t,ht,sub_eq_zero.mp e,fun s hs => ?_⟩
  rw [add_assoc, ← add_smul]
  exact sub_pos.mp (p _ (lt_add_of_pos_right _ hs))

private theorem side_limit (a : Body A) (c : Body C)
    (fin : F.Finite) (sel : Selects F A C) (same : H A w = H C w)
    (pos : ∀ s : ℝ, 0 < s → H C (w+s • v) < H A (w+s • v)) :
    ∃ f ∈ F, ⟪w,f⟫ = 0 ∧ 0 < ⟪v,f⟫ ∧
      ∃ q ∈ A, H A w = ⟪w,q⟫ ∧ ∀ p ∈ C, H C w = ⟪w,p⟫ → ⟪v,p⟫ < ⟪v,q⟫ := by
  obtain ⟨s,_,ps,lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let n (k : ℕ) := w + s k • v
  have tn : Tendsto n atTop (𝓝 w) := by
    simpa using (tendsto_const_nhds (x := w)).add (lim.smul_const v)
  choose y ya my using fun k => attain a (n k)
  choose g gf mg using fun k => sel (n k)
  obtain ⟨⟨q,f⟩,⟨qa,ff⟩,φ,mφ,tc⟩ := (a.compact.prod fin.isCompact).tendsto_subseq
    (x := fun k => (y k,g k)) (fun k => ⟨ya k,gf k⟩)
  have tq : Tendsto (y ∘ φ) atTop (𝓝 q) := (continuous_fst.tendsto (q,f)).comp tc
  have tf : Tendsto (g ∘ φ) atTop (𝓝 f) := (continuous_snd.tendsto (q,f)).comp tc
  have ef : ∀ᶠ k in atTop, g (φ k) = f := by
    have o := (fin.sdiff (t := {f})).isClosed.isOpen_compl
    filter_upwards [tf.eventually (o.mem_nhds (by simp))] with k hk
    by_contra ne
    exact hk ⟨gf _,ne⟩
  have tw := tn.comp mφ.tendsto_atTop
  have ta := ((a.continuous_support 0).tendsto w).comp tw
  have tb := ((c.continuous_support 0).tendsto w).comp tw
  have eq : H A w = ⟪w,q⟫ := tendsto_nhds_unique_of_eventuallyEq ta
    (tw.inner tq) (Eventually.of_forall fun k => my (φ k))
  have wf : ⟪w,f⟫ = 0 := by
    have h : H A w - H C w = ⟪w,f⟫ := tendsto_nhds_unique_of_eventuallyEq
      (ta.sub tb) (tw.inner tf) (Eventually.of_forall fun k => mg (φ k))
    simpa only [same,sub_self] using h.symm
  have gap (k) (e : g k = f) : H A (n k) - H C (n k) = s k * ⟪v,f⟫ := by
    rw [mg,e]
    simp only [n,inner_add_left,real_inner_smul_left,wf,zero_add]
  obtain ⟨k,hk⟩ := ef.exists
  have pf : 0 < ⟪v,f⟫ := by
    have h : 0 < H A (n (φ k)) - H C (n (φ k)) := sub_pos.mpr (pos _ (ps _))
    rw [gap _ hk] at h
    exact pos_of_mul_pos_right h (ps _).le
  refine ⟨f,ff,wf,pf,q,qa,eq,fun p hp ep => ?_⟩
  refine (lt_add_of_pos_right _ pf).trans_le ?_
  apply ge_of_tendsto (tendsto_const_nhds.inner tq)
  filter_upwards [ef] with j ej
  have l := leH c (n (φ j)) hp
  have r := leH a w (ya (φ j))
  have b := gap _ ej
  rw [my] at b
  simp only [n,inner_add_left,real_inner_smul_left] at l b
  rw [same,ep] at r
  change _ ≤ ⟪v,y (φ j)⟫
  apply le_of_mul_le_mul_left _ (ps (φ j))
  linarith only [l,b,r]

private theorem endpoint_bound (a : Body A) (c : Body C)
    (fin : F.Finite) (sel : Selects F A C) (same : H A w = H C w) (nw : w ≠ 0)
    (pos : ∀ s : ℝ, 0 < s → H C (w+s • v) < H A (w+s • v)) (u : E) :
    ∃ f ∈ F, ∃ p ∈ endpoints C f, p ∈ C ∧ H C w = ⟪w,p⟫ ∧
      ∀ d, Bound A C u d → ⟪u,p⟫ ≤ d := by
  obtain ⟨f,ff,wf,pf,q,qa,eq,above⟩ := side_limit a c fin sel same pos
  have nf : f ≠ 0 := by intro e; simp [e] at pf
  let S := C ∩ {y | H C w = ⟪w,y⟫}
  have k : IsCompact S := c.compact.inter_right
    (isClosed_eq continuous_const (continuous_const.inner continuous_id))
  obtain ⟨z,hz,ez⟩ := attain c w
  obtain ⟨p,⟨pc,ep⟩,maxp⟩ := k.exists_isMaxOn (f := fun y => ⟪v,y⟫)
    ⟨z,hz,ez⟩ (continuous_const.inner continuous_id).continuousOn
  change H C w = ⟪w,p⟫ at ep
  have outside {y} (ey : H C w = ⟪w,y⟫) (lt : ⟪v,p⟫ < ⟪v,y⟫) : y ∉ C :=
    fun mc => lt.not_ge (maxp (show y ∈ S from ⟨mc,ey⟩))
  have tip : Tip C f w p := by
    refine ⟨pc,fun y hy => (leH c w hy).trans_eq ep,fun t pt => outside ?_ ?_⟩
    · rw [inner_add_right,real_inner_smul_right,wf,mul_zero,add_zero,ep]
    · rw [inner_add_right,real_inner_smul_right]
      exact lt_add_of_pos_right _ (mul_pos pt pf)
  refine ⟨f,ff,p,⟨nf,w,nw,wf,tip⟩,pc,ep,fun d bd => ?_⟩
  by_cases pa : p ∈ A
  · let r (t : ℝ) := (1-t) • p + t • q
    have cr : Continuous (fun t => ⟪u,r t⟫) := by unfold r; fun_prop
    have h : ⟪u,r 0⟫ ≤ d := by
      apply le_of_tendsto ((cr.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))] with t pt lt
      change 0 < t at pt
      have ra : r t ∈ A := a.convex pa qa (sub_nonneg.mpr (le_of_lt lt)) pt.le (sub_add_cancel _ _)
      refine bd.1 _ ra (outside ?_ ?_)
      · unfold r
        rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,← ep,← eq,same]
        ring
      · unfold r
        rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
        linarith only [mul_pos pt (sub_pos.mpr (above p pc ep))]
    simpa [r] using h
  · exact bd.2 p pc pa

theorem dominate [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E = 2) (a : Body A) (c : Body C)
    (fin : F.Finite) (sel : Selects F A C) (same : H A u = H C u) (nu : u ≠ 0)
    (xa : x ∈ A) (xc : x ∉ C) :
    ∃ f ∈ F, ∃ p ∈ endpoints C f, ⟪u,x⟫ ≤ ⟪u,p⟫ ∧
      ∀ d, Bound A C u d → ⟪u,p⟫ ≤ d := by
  obtain ⟨v,sep,nz⟩ := separating_direction dim c xc nu
  obtain ⟨t,pt,e,pos⟩ := turn a c same xa sep
  obtain ⟨f,hf,p,hp,pc,ep,bd⟩ := endpoint_bound a c fin sel e (nz t) pos u
  refine ⟨f,hf,p,hp,?_,bd⟩
  have l := (leH a (u+t • v) xa).trans_eq (e.trans ep)
  rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left] at l
  linarith only [l,mul_le_mul_of_nonneg_left ((leH c v pc).trans sep.le) pt]

end Matheron.SignedCaps
