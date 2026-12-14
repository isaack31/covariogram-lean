import LensSlide

open Set Filter MeasureTheory
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

variable {D S : Set Base} {r : Base → ℝ}

/-- A mixed midpoint inequality makes the difference of the two
readings constant. Sum on a regular mesh with the second reading
shifted forward by one step, then let the mesh size tend to zero. -/
theorem mixed_midpoint {A B : Base → ℝ} (cv : Convex ℝ S)
    (ca : ContinuousOn A S) (cb : ContinuousOn B S)
    (mid : ∀ x ∈ S, ∀ y ∈ S, ∀ z, x+y = z+z → A x + B y ≤ A z + B z)
    {x y : Base} (hx : x ∈ S) (hy : y ∈ S) : A x - B x ≤ A y - B y := by
  let p (u : ℝ) := (1-u) • x + u • y
  have pm (u) (hu : u ∈ Icc (0:ℝ) 1) : p u ∈ S :=
    cv hx hy (sub_nonneg.mpr hu.2) hu.1 (by ring)
  have cp : Continuous p := by unfold p;fun_prop
  let t (n : ℕ) := 1/((n:ℝ)+1)
  have small : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have bound (n : ℕ) : A x - A (p (1-t n)) ≤ B (p (t n)) - B y := by
    have unit : ((n:ℝ)+1)*t n = 1 := by unfold t;field_simp
    have pos : 0 ≤ t n := by unfold t;positivity
    let q (j : ℕ) := p (j*t n)
    have mem (j : ℕ) (hj : j ≤ n+1) : q j ∈ S := by
      refine pm _ ⟨by positivity,?_⟩
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj : (j:ℝ) ≤ n+1) pos).trans_eq unit
    have step (i : ℕ) (hi : i ≤ n) : A x - A (q i) ≤ B (p (t n)) - B (q (i+1)) := by
      induction i with
      | zero => simp [q,p]
      | succ i ih =>
        have e : q i + q (i+2) = q (i+1) + q (i+1) := by
          unfold q p
          push_cast
          module
        have h := mid _ (mem i (by omega)) _ (mem (i+2) (by omega)) _ e
        have l := ih (by omega)
        change A x - A (q (i+1)) ≤ B (p (t n)) - B (q (i+2))
        linarith only [h,l]
    have m := step n le_rfl
    have v : (n:ℝ)*t n = 1-t n := by linarith only [unit]
    simpa only [q,v,Nat.cast_add,Nat.cast_one,unit,
      show p 1 = y by simp [p]] using m
  have l : Tendsto (fun n => p (1-t n)) atTop (𝓝[S] y) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (fun n => pm _ ?_)⟩
    · simpa [p,Function.comp_def] using (cp.tendsto (1-0)).comp ((tendsto_const_nhds (x := (1:ℝ))).sub small)
    · unfold t
      exact ⟨sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by simp)),sub_le_self _ (by positivity)⟩
  have d : Tendsto (fun n => p (t n)) atTop (𝓝[S] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (fun n => pm _ ?_)⟩
    · simpa [p,Function.comp_def] using (cp.tendsto 0).comp small
    · unfold t
      exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by simp)⟩
  have eq : A x - A y ≤ B x - B y :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds.sub ((ca y hy).tendsto.comp l))
      (((cb x hx).tendsto.comp d).sub tendsto_const_nhds) (Eventually.of_forall bound)
  linarith only [eq]

/-- Three coincident overlaps force identical end readings using only
the first moment. The midpoint identity alone gives an affine trace. -/
theorem MomentEven.slide_equal (h : MomentEven D r 1) (k : IsCompact D) (b : ConcaveOn ℝ D r)
    (c : ContinuousOn r D) {u v w : Base} (mid : v = (1/2:ℝ) • u + (1/2:ℝ) • w)
    (hu : lens D u = S) (hv : lens D v = S) (hw : lens D w = S)
    (full : (interior S).Nonempty) {x : Base} (hx : x ∈ S) :
    r (x-u) = r (x-w) := by
  have l : IsCompact S := hu ▸ lens_compact k u
  have cv : Convex ℝ S := hu ▸ lens_convex b.1 u
  let G (t y : Base) := r (y-t)
  have cg {t} (e : lens D t = S) : ContinuousOn (G t) S := by rw [← e];exact on_sub c
  have mass {t} (e : lens D t = S) : (∫ y in S, G t y) = ∫ y in S, r y := by
    rw [← e]
    simpa only [G,lens,pow_one] using (h.intersection k b.1 c t).symm
  have cross (a) (ha : a ∈ S) (d) (hd : d ∈ S) (z : Base) (e : a+d = z+z) :
      G u a + G w d ≤ G u z + G w z := by
    have half : (0:ℝ) ≤ 1/2 := by norm_num
    have sum : (1/2:ℝ)+1/2 = 1 := by norm_num
    have m : (1/2:ℝ) • a + (1/2:ℝ) • d = z := by rw [← smul_add,e,smul_add,← add_smul,sum,one_smul]
    have j := h.slide k b c half half sum mid hu hv hw full (m ▸ cv ha hd half half sum : z ∈ S)
    have n := b.2 (show a ∈ lens D u by rwa [hu]).2 (show d ∈ lens D w by rwa [hw]).2 half half sum
    rw [smul_sub,smul_sub,sub_add_sub_comm,m,← mid,j,smul_eq_mul,smul_eq_mul] at n
    unfold G
    linarith only [n]
  have zero : ∫ y in S, G u y - G w y = 0 := by
    rw [integral_sub ((cg hu).integrableOn_compact l) ((cg hw).integrableOn_compact l),
      mass hu,mass hw,sub_self]
  have eq (y) (hy : y ∈ S) : G u y - G w y = G u x - G w x :=
    le_antisymm (mixed_midpoint cv (cg hu) (cg hw) cross hy hx)
      (mixed_midpoint cv (cg hu) (cg hw) cross hx hy)
  have z := (setIntegral_congr_fun l.measurableSet eq).symm.trans zero
  let : (volume : Measure Base).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have p := ENNReal.toReal_pos (lt_of_lt_of_le (isOpen_interior.measure_pos volume full)
    (measure_mono interior_subset)).ne' l.measure_lt_top.ne
  rw [setIntegral_const,smul_eq_mul] at z
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left p.ne')

end Matheron.Fibre.Modes.Horizontal
