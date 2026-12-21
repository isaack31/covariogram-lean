import EdgeDecay
import EdgeSections

/-! A vertical endpoint contributes exactly its horizontal face. The
amplitudes vary in both complex coordinates, while the oscillatory
multiplier has norm one. -/
open Set MeasureTheory Filter Metric
open scoped Topology
noncomputable section
namespace Matheron.DoubleTilt.Turn.Edge

abbrev Input := ℕ × ℂ × ℂ
abbrev near (p : ℂ × ℂ) : Filter Input := (atTop : Filter ℕ) ×ˢ 𝓝 p

def wave (p : ℂ × ℂ) (z : ℝ × ℝ) : ℂ :=
  Complex.exp ((p.1 * Complex.I) * (z.1:ℂ) + (p.2 * Complex.I) * (z.2:ℂ))

def mode (a : ℝ → ℝ) (n : ℕ) (p : ℂ × ℂ) (x : ℝ) :=
  wave p (x,a x) * phase n (a x-1)

variable {S : Set (ℝ × ℝ)} {D : Set ℝ} {a : ℝ → ℝ} {h s : ℝ}

theorem EndAt.wave_int (A : EndAt S D a h s) (k : IsCompact S) (p : ℂ × ℂ) :
    IntegrableOn (fun x => wave p (x,a x)) D := by
  have kd : IsCompact D := A.proj.symm ▸ k.image continuous_fst
  obtain ⟨C,bd⟩ := k.exists_bound_of_continuousOn
    (show Continuous (wave p) by unfold wave; fun_prop).continuousOn
  have ma := A.meas k
  refine (integrableOn_const (C := C) kd.measure_lt_top.ne).mono' (by unfold wave; fun_prop) ?_
  filter_upwards [ae_restrict_mem kd.measurableSet] with x hx
  exact bd _ (A.mem _ hx)

theorem EndAt.mode_int (A : EndAt S D a h s) (k : IsCompact S) (n : ℕ) (p : ℂ × ℂ) :
    IntegrableOn (mode a n p) D :=
  integrable_phase ((A.meas k).sub measurable_const) (A.wave_int k p) n

private theorem fixed (A : EndAt S D a h s) (k : IsCompact S) (cv : Convex ℝ S)
    (bound : ∀ z ∈ S, z.2 ≤ 1) (hh : h = 1 ∨ h = -1)
    (face : ∀ x, (x,h) ∈ S ↔ |x| ≤ 1) (p : ℂ × ℂ) :
    Tendsto (fun n => ∫ x in D, mode a n p x) atTop
      (𝓝 (∫ x in Icc (-1:ℝ) 1, wave p (x,h))) := by
  let F : Set ℝ := {x | (x,h) ∈ S}
  have eq : F = Icc (-1:ℝ) 1 := by ext x; exact (face x).trans abs_le
  have sub : F ⊆ D := fun x hx => A.proj.symm ▸
    (show x ∈ Prod.fst '' S from ⟨(x,h),hx,rfl⟩)
  have mF : MeasurableSet F := eq.symm ▸ measurableSet_Icc
  have kd : IsCompact D := A.proj.symm ▸ k.image continuous_fst
  have ma := A.meas k
  have pos : ∀ᵐ x ∂volume.restrict (D \ F), a x - 1 ≤ 0 := by
    filter_upwards [ae_restrict_mem (kd.measurableSet.inter mF.compl)] with x hx
    exact sub_nonpos.mpr (bound _ (A.mem x hx.1))
  have small : Tendsto (fun n => ∫ x in D \ F, mode a n p x) atTop (𝓝 0) :=
    decay (ma.sub measurable_const) (A.ac k cv 1) pos
      (show Measurable (fun x => wave p (x,a x)) by unfold wave; fun_prop)
      ((A.wave_int k p).mono_set sdiff_subset)
  rw [← eq]
  have term := small.add (tendsto_const_nhds (x := ∫ x in F, wave p (x,h)))
  rw [zero_add] at term
  refine term.congr fun n => ?_
  have on_face : (∫ x in F, mode a n p x) = ∫ x in F, wave p (x,h) := by
    apply setIntegral_congr_fun mF
    intro x hx
    have e := le_antisymm (A.best h x hx) (by simpa using A.order _ _ (A.mem _ (sub hx)))
    have ah : a x = h := by rcases A.sign with rfl | rfl <;> linarith
    rw [mode,ah,phase_face n hh,mul_one]
  rw [setIntegral_sdiff mF (A.mode_int k n p) sub,on_face,sub_add_cancel]

private theorem variation (A : EndAt S D a h s) (k : IsCompact S) (p : ℂ × ℂ) :
    Tendsto (fun i : Input => ∫ x in D, mode a i.1 i.2 x - mode a i.1 p x)
      (near p) (𝓝 0) := by
  have kd : IsCompact D := A.proj.symm ▸ k.image continuous_fst
  have ct : Continuous (Function.uncurry wave) := by
    unfold Function.uncurry wave
    fun_prop
  obtain ⟨C,bd⟩ := ((isCompact_closedBall p 1).prod k).exists_bound_of_continuousOn ct.continuousOn
  have tq : Tendsto (fun i : Input => i.2) (near p) (𝓝 p) := tendsto_snd
  let diff (i : Input) (x : ℝ) := mode a i.1 i.2 x - mode a i.1 p x
  have lim : Tendsto (fun i => ∫ x in D, diff i x) (near p)
      (𝓝 (∫ _x in D, (0:ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C+C)
      (Eventually.of_forall fun i => ((A.mode_int k i.1 i.2).sub
        (A.mode_int k i.1 p)).aestronglyMeasurable) ?_
      (integrableOn_const kd.measure_lt_top.ne) ?_
    · filter_upwards [tq.eventually (closedBall_mem_nhds _ zero_lt_one)] with i hi
      filter_upwards [ae_restrict_mem kd.measurableSet] with x hx
      change ‖mode a i.1 i.2 x - mode a i.1 p x‖ ≤ C+C
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [mode,norm_mul,norm_phase,mul_one]
        exact bd (i.2,(x,a x)) ⟨hi,A.mem x hx⟩
      rw [mode,norm_mul,norm_phase,mul_one]
      exact bd (p,(x,a x)) ⟨mem_closedBall_self zero_le_one,A.mem x hx⟩
    filter_upwards with x
    have st : Tendsto (fun i : Input => wave i.2 (x,a x))
        (near p) (𝓝 (wave p (x,a x))) :=
      (show Continuous (fun q => wave q (x,a x)) by unfold wave; fun_prop).continuousAt.tendsto.comp tq
    have t := (st.sub (tendsto_const_nhds (x := wave p (x,a x)))).norm
    rw [sub_self,norm_zero] at t
    refine squeeze_zero_norm' (Eventually.of_forall fun i => ?_) t
    change ‖mode a i.1 i.2 x - mode a i.1 p x‖ ≤ ‖wave i.2 (x,a x) - wave p (x,a x)‖
    rw [mode,mode,← sub_mul,norm_mul,norm_phase,mul_one]
  rw [integral_zero] at lim
  exact lim

theorem EndAt.limit (A : EndAt S D a h s) (k : IsCompact S) (cv : Convex ℝ S)
    (bound : ∀ z ∈ S, z.2 ≤ 1) (hh : h = 1 ∨ h = -1)
    (face : ∀ x, (x,h) ∈ S ↔ |x| ≤ 1) (p : ℂ × ℂ) :
    Tendsto (fun i : Input => ∫ x in D, mode a i.1 i.2 x) (near p)
      (𝓝 (∫ x in Icc (-1:ℝ) 1, wave p (x,h))) := by
  have lim := (variation A k p).add ((fixed A k cv bound hh face p).comp tendsto_fst)
  rw [zero_add] at lim
  refine lim.congr fun i => ?_
  change (∫ x in D, mode a i.1 i.2 x - mode a i.1 p x) +
    (∫ x in D, mode a i.1 p x) = ∫ x in D, mode a i.1 i.2 x
  erw [integral_sub (A.mode_int k i.1 i.2) (A.mode_int k i.1 p),sub_add_cancel]

end Matheron.DoubleTilt.Turn.Edge
