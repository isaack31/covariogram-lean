import VerticalRay
import AxialNumbers

/-! Upper comparisons on the coordinate axes in a John frame. -/
open Set MeasureTheory Real Matheron.FourRays
open scoped Pointwise
noncomputable section
namespace Matheron.Boundary

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {T : Set E} {μ : E ≃L[ℝ] (ℝ × ℝ)} {β γ θ : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem image_neg (sym : -T = T) (e : E ≃L[ℝ] (ℝ × ℝ)) :
    ∀ p ∈ e '' T, -p ∈ e '' T := by
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨-p,by rw [← sym]; exact neg_mem_neg.mpr hp,map_neg e p⟩

private theorem axis_upper (body : Body T) (sym : -T = T) (e : E ≃L[ℝ] (ℝ × ℝ))
    (axis : ∀ p, (e p).1 = (cos θ*(μ p).1 + sin θ*(μ p).2)/1)
    (disk : ∀ p, (e p).1^2+(e p).2^2 ≤ 1 → p ∈ T)
    {t H W : ℝ} (pos : 0 < t) (height : 1 ≤ H) (pw : 0 ≤ W) (phase : t*H ≤ π+π/2)
    (strip : ∀ p ∈ T, |(e p).1| ≤ H) (bound : ∀ p ∈ T, |(e p).2| ≤ W)
    (test : ∀ w, Axial w t H W → (∫ s in Ioc (0:ℝ) H, cos (t*s)*w s) ≤ 0) :
    (areaRay T μ (rayDir θ) t).re ≤ 0 := by
  let D := e '' T
  have k : IsCompact D := body.compact.image e.continuous
  have ball (x y : ℝ) (h : x^2+y^2 ≤ 1) : (y,x) ∈ D := by
    refine ⟨e.symm (y,x),disk _ ?_,e.apply_symm_apply _⟩
    rw [e.apply_symm_apply,add_comm]
    exact h
  have cap : ∀ p ∈ D, |p.1| ≤ H := by rintro _ ⟨p,hp,rfl⟩; exact strip p hp
  obtain ⟨int,eq⟩ := Panel.strip_transform k (image_neg sym e) (zero_le_one.trans height) cap t
  have data : Axial (fun s => width D s/2) t H W := by
    refine ⟨by simpa only [mul_div_assoc] using int.div_const 2,
      fun s => div_nonneg measureReal_nonneg zero_le_two,?_,?_,pos,height,phase⟩
    · intro s u h
      rcases le_or_gt u 0 with l|p
      · exact l.trans (div_nonneg measureReal_nonneg zero_le_two)
      have sub : Icc (-u) u ⊆ Fibre.slice D s := by
        intro y hy
        apply ball
        rw [← sq_abs y]
        exact (add_le_add (pow_le_pow_left₀ (abs_nonneg y) (abs_le.mpr hy) 2) le_rfl).trans
          (by rwa [add_comm])
      have a := measureReal_mono (μ := volume) sub (Fibre.slice_compact k s).measure_lt_top.ne
      rw [volume_real_Icc_of_le (neg_le_self p.le)] at a
      unfold width
      linarith only [a]
    · intro s
      apply half_width_bound pw
      rintro x ⟨p,hp,h⟩
      rw [← show (e p).2 = x from congrArg Prod.snd h]
      exact bound p hp
  have sign := test _ data
  simp only [← mul_div_assoc,integral_div] at sign
  obtain ⟨c,pc,lin⟩ := area_chart body e axis
  specialize lin t
  rw [div_one,eq,← Complex.ofReal_mul] at lin
  rw [lin,Complex.ofReal_re]
  exact mul_nonpos_of_nonneg_of_nonpos pc.le (by linarith only [sign])

theorem axial_signs (body : Body T) (sym : -T = T) (f : JohnFrame T μ β γ) :
    (areaRay T μ (rayDir 0) 4.15).re ≤ 0 ∧ (areaRay T μ (rayDir (π/2)) 3.87).re ≤ 0 := by
  constructor
  · exact axis_upper (H := 1) (W := 1.155) body sym μ (by intro p; simp) f.disk
      (by norm_num) le_rfl (by norm_num) (by linarith only [pi_gt_d2])
      (fun p hp => (f.strips p hp).1) (fun _ hp => frame_height f sym hp)
      (fun _ h => h.horizontal)
  · let e := μ.trans (LinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearEquiv
    refine axis_upper (H := 1.155) (W := 1) body sym e ?_ ?_ (by norm_num)
      (by norm_num) zero_le_one (by linarith only [pi_gt_d2])
      (fun _ hp => frame_height f sym hp) (fun p hp => (f.strips p hp).1)
      (fun _ h => h.vertical)
    · intro p
      rw [cos_pi_div_two,sin_pi_div_two,zero_mul,zero_add,one_mul,div_one]
      rfl
    · intro p hp
      exact f.disk _ (by rw [add_comm]; exact hp)

end Matheron.Boundary
