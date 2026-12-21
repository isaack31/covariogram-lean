import SineBox

/-! Connect two turns with one vertical detour and take their horizontal
ends back to the normal axis. Singular intermediate crossings cause no
difficulty. No uniqueness or labelling of roots along the paths is needed. -/
open Set Filter Metric Complex
open scoped Topology
noncomputable section
namespace Matheron.DoubleTilt.Turn

variable {F G : ℂ → ℂ → ℂ} {A B : ℕ → ℂ → ℂ → ℂ} {c d r : ℝ}

theorem isolated_sine (w : ℂ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ z ∈ sphere w r, sin z ≠ 0 := by
  have an := Complex.analyticOnNhd_univ_iff_differentiable.mpr differentiable_sin
  have off := (an w (mem_univ _)).eventually_eq_zero_or_eventually_ne_zero.resolve_left (by
    intro h
    have e := an.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := (0:ℂ)))
      isPreconnected_univ (mem_univ w) h (mem_univ ((Real.pi:ℂ)/2))
    simp [sin_pi_div_two] at e)
  obtain ⟨s,hs,sub⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp off)
  filter_upwards [show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs)] with r hr rs
  intro z hz
  have e := mem_sphere.mp hz
  exact sub (show z ∈ ball w s by rw [mem_ball,e]; exact rs)
    (show z ≠ w from dist_pos.mp (e.trans_gt hr))

theorem vertical_slice (df : Differentiable ℂ (Function.uncurry F)) (w : ℂ) :
    Differentiable ℂ (F w) :=
  df.comp (show Differentiable ℂ (fun z : ℂ => (w,z)) by fun_prop)

private theorem edge (w : ℂ) (hr : 0 < r) : w+r ∈ sphere w r := by
  simp [abs_of_pos hr]

private theorem transverse (h : ClearBox F c d r) (hr : 0 < r) :
    Clear (Function.swap F) ((d:ℂ)+r) c r := fun _ hz =>
  h _ hz _ (sphere_subset_closedBall (edge _ hr))

private theorem horizontal (h : ClearBox F c d r) (hr : 0 < r) :
    Clear F ((c:ℂ)+r) d r := h _ (sphere_subset_closedBall (edge _ hr))

private theorem swap (df : Differentiable ℂ (Function.uncurry F)) :
    Differentiable ℂ (Function.uncurry (Function.swap F)) :=
  df.comp (show Differentiable ℂ (fun t : ℂ × ℂ => (t.2,t.1)) by fun_prop)

private theorem swap_limit (lim : SineLimit A B) :
    TendstoLocallyUniformly (fun n => Function.uncurry (Function.swap (A n) * Function.swap (B n)))
      (fun p => sin p.1 * sinc p.2) atTop := by
  have eq : (fun p : ℂ × ℂ => sin p.1 * sinc p.2) =
      (fun p : ℂ × ℂ => sinc p.1 * sin p.2) ∘ Prod.swap := funext fun _ => mul_comm _ _
  rw [eq]
  exact TendstoLocallyUniformly.comp lim Prod.swap continuous_swap

/-- All product zeros in both axis disks have to belong to the same factor. -/
def Joined (F G : ℂ → ℂ → ℂ) (d r : ℝ) : Prop :=
  (Clear F 0 0 r ∧ Clear F 0 d r) ∨ (Clear G 0 0 r ∧ Clear G 0 d r)

theorem join_turns (lim : SineLimit A B) (nc : (c:ℂ) ≠ 0)
    (hc : sin c = 0) (hd : sin d = 0)
    (da : ∀ n, Differentiable ℂ (Function.uncurry (A n)))
    (db : ∀ n, Differentiable ℂ (Function.uncurry (B n))) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop, ConjugateZeros (A n) (B n) →
      Separate (A n) (B n) c 0 (4*r) → Separate (A n) (B n) c d (4*r) →
      Joined (A n) (B n) d r := by
  have base : sin ((0:ℝ):ℂ) = 0 := by simp
  filter_upwards [show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin,
    isolated_sine ((0:ℝ):ℂ),isolated_sine c,isolated_sine d,
    clear_of_sine_limit lim nc hc base da db,clear_of_sine_limit lim nc hc hd da db]
    with r hr lo side hi bottom top
  have rim (z) (hz : z ∈ sphere (c:ℂ) r) : sinc z ≠ 0 := by
    intro e
    exact side z hz (by rw [← sinc_eq,e,mul_zero])
  have an : Differentiable ℂ sinc := fun z =>
    ((differentiable_sin.analyticAt z).dslope 0).differentiableAt
  have row := fun {y : ℝ} (hy : sin y = 0) (bd : ∀ z ∈ sphere (y:ℂ) r, sin z ≠ 0) =>
    transfer (fun n => (da n).continuous) (fun n => (db n).continuous)
      (fun n => vertical_slice (da n)) (fun n => vertical_slice (db n)) lim an differentiable_sin.continuous
      (rim _ (edge _ hr)) (sinc_zero.trans_ne one_ne_zero) hy hr bd
  have col := transfer (fun n => (swap (da n)).continuous) (fun n => (swap (db n)).continuous)
    (fun n => vertical_slice (swap (da n))) (fun n => vertical_slice (swap (db n))) (swap_limit lim)
    differentiable_sin an.continuous (lo _ (edge _ hr)) (hi _ (edge _ hr))
    ((mul_eq_zero.mp ((sinc_eq c).trans hc)).resolve_left nc) hr rim
  filter_upwards [bottom,top,row base lo,row hd hi,col] with n a b bot endpt link
  intro real clearA clearB
  have botA := a real clearA
  have topB := b real clearB
  have stop := link.2.2
  rcases botA with f|g <;> rcases topB with h|k
  · exact .inl ⟨by simpa using bot.1 (horizontal f hr),endpt.1 (horizontal h hr)⟩
  · exact (stop ⟨link.1 (transverse f hr),transverse k hr⟩).elim
  · exact (stop ⟨transverse h hr,link.2.1 (transverse g hr)⟩).elim
  exact .inr ⟨by simpa using bot.2.1 (horizontal g hr),endpt.2.1 (horizontal k hr)⟩

end Matheron.DoubleTilt.Turn
