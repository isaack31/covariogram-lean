import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! A maximum principle for chord midpoints. The length need only be
nondecreasing on the interval tested. Neither graph is differentiated. -/
open Set Filter MeasureTheory intervalIntegral
open scoped Topology
noncomputable section
namespace Matheron.Chord
variable {w f : ℝ → ℝ} {a x b m : ℝ}

/-- The two integrals agree for every initial interval. Functions on
a compact interval can be extended constantly at either endpoint. -/
def Balance (w f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ t ∈ Icc 0 a, (∫ s in (0:ℝ)..t, f s * w s) = ∫ s in (0:ℝ)..t, f s * w (t-s)

theorem Balance.sub (e : Balance w f a) (cw : Continuous w) (cf : Continuous f) (c : ℝ) :
    Balance w (fun s => c - f s) a := by
  intro t ht
  simp only [sub_mul]
  rw [integral_sub ((cw.const_mul c).intervalIntegrable _ _)
      ((show Continuous (fun t => f t * w t) by fun_prop).intervalIntegrable _ _),
    integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_comp_sub_left w t,sub_self,sub_zero,e t ht]

private theorem gain (cw : Continuous w) (cf : Continuous f)
    (mono : MonotoneOn w (Icc 0 x)) (nn : ∀ t ∈ Icc 0 x, 0 ≤ w t)
    (pos : ∀ t ∈ Icc 0 x, 0 ≤ f t) (hb : 0 ≤ b) (low : ∀ t ∈ Icc 0 b, m ≤ f t)
    (y : ℝ) (by' : b ≤ y) (yx : y ≤ x) :
    m * ((∫ s in (0:ℝ)..b, w (x-s)) - ∫ s in (0:ℝ)..b, w (y-s)) ≤
      (∫ s in (0:ℝ)..x, f s * w (x-s)) - ∫ s in (0:ℝ)..y, f s * w (y-s) := by
  let G := fun z s => f s * w (z-s)
  have ig (z l r) : IntervalIntegrable (G z) volume l r :=
    Continuous.intervalIntegrable (by unfold G; fun_prop) _ _
  have ge {s} (hs : s ∈ Icc 0 y) : 0 ≤ w (x-s) - w (y-s) :=
    sub_nonneg.mpr (mono ⟨sub_nonneg.mpr hs.2,by linarith [hs.1]⟩
      ⟨sub_nonneg.mpr (hs.2.trans yx),sub_le_self _ hs.1⟩ (sub_le_sub_right yx _))
  have start : m * ((∫ s in (0:ℝ)..b, w (x-s)) - ∫ s in (0:ℝ)..b, w (y-s)) ≤
      (∫ s in (0:ℝ)..b, G x s) - ∫ s in (0:ℝ)..b, G y s := by
    rw [← integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),← intervalIntegral.integral_const_mul,
      ← integral_sub (ig x _ _) (ig y _ _)]
    refine integral_mono_on hb (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((ig x _ _).sub (ig y _ _)) fun s hs => ?_
    unfold G
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_right (low s hs) (ge ⟨hs.1,hs.2.trans by'⟩)
  have mid : (∫ s in b..y, G y s) ≤ ∫ s in b..y, G x s := by
    refine integral_mono_on by' (ig y _ _) (ig x _ _) fun s hs => ?_
    have h := hb.trans hs.1
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp (ge ⟨h,hs.2⟩))
      (pos s ⟨h,hs.2.trans yx⟩)
  have tail : 0 ≤ ∫ s in y..x, G x s := by
    refine integral_nonneg yx fun s hs => ?_
    have h := hb.trans (by'.trans hs.1)
    exact mul_nonneg (pos s ⟨h,hs.2⟩) (nn _ ⟨sub_nonneg.mpr hs.2,sub_le_self _ h⟩)
  change _ ≤ (∫ s in (0:ℝ)..x, G x s) - ∫ s in (0:ℝ)..y, G y s
  rw [← integral_add_adjacent_intervals (ig x 0 y) (ig x y x),
    ← integral_add_adjacent_intervals (ig x 0 b) (ig x b y),
    ← integral_add_adjacent_intervals (ig y 0 b) (ig y b y)]
  linarith only [start,mid,tail]

private theorem left_derivative {F : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt F d x)
    (hb : b < x) (le : ∀ y ∈ Ioo b x, F y ≤ F x) : 0 ≤ d := by
  have lim : Tendsto (slope F x) (𝓝[<] x) (𝓝 d) :=
    hd.tendsto_slope.mono_left (nhdsWithin_mono _ (fun _ h => ne_of_lt h))
  refine ge_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsLT hb] with y hy
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (le y hy)) (sub_nonpos.mpr hy.2.le)

private theorem primitive (cw : Continuous w) (y : ℝ) :
    HasDerivAt (fun z => ∫ s in (0:ℝ)..z, w s) (w y) y :=
  integral_hasDerivAt_right (cw.intervalIntegrable _ _)
    cw.stronglyMeasurable.stronglyMeasurableAtFilter cw.continuousAt

private theorem no_first_zero (cw : Continuous w) (cf : Continuous f)
    (mono : MonotoneOn w (Icc 0 x)) (nn : ∀ t ∈ Icc 0 x, 0 ≤ w t)
    (hx : 0 < x) (rise : w 0 < w x) (e : Balance w f x)
    (pos : ∀ t ∈ Ico 0 x, 0 < f t) (zero : f x = 0) : False := by
  obtain ⟨u,hu,low⟩ := ((cw.continuousAt (x := 0)).eventually
    (gt_mem_nhds rise) |>.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
      (show ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Ioo (0:ℝ) x from Ioo_mem_nhdsGT hx) |>.exists
  change w u < w x at hu
  let b := x-u
  have hb : 0 < b := sub_pos.mpr low.2
  have bx : b < x := sub_lt_self _ low.1
  obtain ⟨s,hs,min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hb.le) cf.continuousOn
  have ps := pos s ⟨hs.1,hs.2.trans_lt bx⟩
  let W := fun z => ∫ t in (0:ℝ)..z, w t
  let G := fun z => (∫ t in (0:ℝ)..z, f t * w t) - f s * (W z - W (z-b))
  have shift : HasDerivAt (fun z => W (z-b)) (w (x-b) * 1) x :=
    (primitive cw (x-b)).comp_of_eq x ((hasDerivAt_id' x).sub_const b) rfl
  have dg : HasDerivAt G (f x * w x - f s * (w x - w (x-b) * 1)) x :=
    (primitive (cf.mul cw) x).sub (HasDerivAt.const_mul (f s) ((primitive cw x).sub shift))
  have pos' : ∀ t ∈ Icc 0 x, 0 ≤ f t := by
    rintro t ⟨ht,lt⟩
    rcases lt.eq_or_lt with rfl|a
    · exact zero.ge
    exact (pos t ⟨ht,a⟩).le
  have step (z : ℝ) : (∫ t in (0:ℝ)..b, w (z-t)) = W z - W (z-b) := by
    rw [integral_comp_sub_left,sub_zero]
    exact (eq_sub_of_add_eq' (integral_add_adjacent_intervals
      (cw.intervalIntegrable 0 (z-b)) (cw.intervalIntegrable (z-b) z)))
  have sign := left_derivative dg bx (by
    intro y hy
    have py := hb.le.trans hy.1.le
    have h := gain cw cf mono nn pos' hb.le (fun _ h => min h) y hy.1.le hy.2.le
    rw [step,step] at h
    unfold G
    rw [e x ⟨hx.le,le_rfl⟩,e y ⟨py,hy.2.le⟩]
    linarith only [h])
  rw [zero,zero_mul,zero_sub,mul_one,show x-b=u by unfold b; ring] at sign
  exact (neg_neg_of_pos (mul_pos ps (sub_pos.mpr hu))).not_ge sign

private theorem Balance.bound (e : Balance w f a) (cw : Continuous w) (cf : Continuous f)
    (mono : MonotoneOn w (Icc 0 a)) (nn : ∀ t ∈ Icc 0 a, 0 ≤ w t)
    (rise : ∀ t ∈ Ioc 0 a, w 0 < w t) (hx : x ∈ Icc 0 a) : f x ≤ f 0 := by
  by_contra! h
  obtain ⟨z,hz,top⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hx.1) cf.continuousOn
  have k : IsCompact (Icc 0 x ∩ f ⁻¹' {f z}) :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage cf)
  obtain ⟨t,⟨ht,eq⟩,first⟩ := k.exists_isMinOn ⟨z,hz,rfl⟩ continuousOn_id
  change f t = f z at eq
  have pt : 0 < t := by
    refine lt_of_le_of_ne ht.1 ?_
    intro zt
    rw [zt,eq] at h
    exact h.not_ge (top (right_mem_Icc.mpr hx.1))
  have sub : Icc 0 t ⊆ Icc 0 a := Icc_subset_Icc_right (ht.2.trans hx.2)
  refine no_first_zero cw (continuous_const.sub cf) (mono.mono sub)
    (fun s hs => nn s (sub hs)) pt (rise t ⟨pt,ht.2.trans hx.2⟩)
    (fun s hs => e.sub cw cf (f z) s (sub hs)) ?_ (sub_eq_zero.mpr eq.symm)
  intro u hu
  have mem : u ∈ Icc 0 x := ⟨hu.1,hu.2.le.trans ht.2⟩
  exact sub_pos.mpr (lt_of_le_of_ne (top mem) fun he => hu.2.not_ge (first ⟨mem,he⟩))

theorem Balance.rising (e : Balance w f a) (cw : Continuous w) (cf : Continuous f)
    (mono : MonotoneOn w (Icc 0 a)) (nn : ∀ t ∈ Icc 0 a, 0 ≤ w t)
    (rise : ∀ t ∈ Ioc 0 a, w 0 < w t) (hx : x ∈ Icc 0 a) : f x = f 0 := by
  have t := (e.sub cw cf 0).bound cw (continuous_const.sub cf) mono nn rise hx
  exact le_antisymm (e.bound cw cf mono nn rise hx) (by linarith only [t])

private theorem Balance.to_peak (e : Balance w f a) (cw : Continuous w) (cf : Continuous f)
    (v : ConcaveOn ℝ (Icc 0 a) w) (nn : ∀ t ∈ Icc 0 a, 0 ≤ w t)
    (hb : b ∈ Icc 0 a) (high : IsMaxOn w (Icc 0 a) b)
    (grow : w 0 < w b) (hx : x ∈ Icc 0 b) : f x = f 0 := by
  have sub : Icc 0 b ⊆ Icc 0 a := Icc_subset_Icc_right hb.2
  have mono : MonotoneOn w (Icc 0 b) := by
    intro u hu t ht ut
    rcases ut.eq_or_lt with rfl|lt
    · exact le_rfl
    rcases ht.2.eq_or_lt with rfl|tb
    · exact high (sub hu)
    have h := v.slope_anti_adjacent (sub hu) hb lt tb
    have left := div_nonneg (sub_nonneg.mpr (high (sub ht))) (sub_nonneg.mpr tb.le)
    have step := (le_div_iff₀ (sub_pos.mpr lt)).mp (left.trans h)
    rw [zero_mul] at step
    exact sub_nonneg.mp step
  have rise : ∀ t ∈ Ioc 0 b, w 0 < w t := by
    intro t ht
    rcases ht.2.eq_or_lt with rfl|lt
    · exact grow
    by_contra! no
    have h := v.slope_anti_adjacent (left_mem_Icc.mpr (hb.1.trans hb.2)) hb ht.1 lt
    exact (div_pos (sub_pos.mpr (no.trans_lt grow)) (sub_pos.mpr lt)).not_ge
      (h.trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr no) (sub_nonneg.mpr ht.1.le)))
  have rest : Balance w f b := fun t ht => e t (sub ht)
  exact rest.rising cw cf mono (fun t ht => nn t (sub ht)) rise hx

/-- Both endpoint identities together determine the midpoint difference
up to a constant whenever the common length is nonconstant. -/
theorem Balance.rigidity (e : Balance w f a)
    (rev : Balance (fun s => w (a-s)) (fun s => f (a-s)) a)
    (cw : Continuous w) (cf : Continuous f) (ha : 0 ≤ a)
    (v : ConcaveOn ℝ (Icc 0 a) w) (nn : ∀ t ∈ Icc 0 a, 0 ≤ w t) :
    (∀ t ∈ Icc 0 a, w t = w 0) ∨ ∀ t ∈ Icc 0 a, f t = f 0 := by
  obtain ⟨z,hz,high⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ha) cw.continuousOn
  have reflect {u : ℝ} (h : u ∈ Icc 0 a) : a-u ∈ Icc 0 a :=
    ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
  have conc : ConcaveOn ℝ (Icc 0 a) (fun u => w (a-u)) := by
    refine ⟨convex_Icc _ _,?_⟩
    intro x hx y hy t u ht hu one
    have eq : a - (t • x + u • y) = t • (a-x) + u • (a-y) := by
      rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,one,one_smul]
    dsimp only
    rw [eq]
    exact v.2 (reflect hx) (reflect hy) ht hu one
  have back {b : ℝ} (hb : b ∈ Icc 0 a) (mx : IsMaxOn w (Icc 0 a) b)
      (lt : w a < w b) {x : ℝ} (hx : x ∈ Icc b a) : f x = f a := by
    have backMax : IsMaxOn (fun u => w (a-u)) (Icc 0 a) (a-b) := by
      intro u hu
      change w (a-u) ≤ w (a-(a-b))
      rw [sub_sub_cancel]
      exact mx (reflect hu)
    have h := rev.to_peak (by fun_prop) (by fun_prop) conc (fun u hu => nn _ (reflect hu))
      (reflect hb) backMax (by simpa using lt)
      (show a-x ∈ Icc 0 (a-b) from ⟨sub_nonneg.mpr hx.2,sub_le_sub_left hx.1 _⟩)
    simpa using h
  have first := left_mem_Icc.mpr ha
  have last := right_mem_Icc.mpr ha
  rcases (show w 0 ≤ w z from high first).eq_or_lt with h0|h0
  · have zero : IsMaxOn w (Icc 0 a) 0 := fun _ h => (high h).trans_eq h0.symm
    rcases (show w a ≤ w 0 from zero last).eq_or_lt with h|h
    · left
      intro t ht
      apply le_antisymm (zero ht)
      rcases ht.1.eq_or_lt with rfl|p
      · exact le_rfl
      rcases ht.2.eq_or_lt with rfl|q
      · exact h.ge
      by_contra! no
      have m := v.slope_anti_adjacent first last p q
      exact (div_pos (sub_pos.mpr (no.trans_eq h.symm)) (sub_pos.mpr q)).not_ge
        (m.trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr no.le) (sub_nonneg.mpr p.le)))
    exact Or.inr fun _ ht => (back first zero h ht).trans (back first zero h first).symm
  right
  rcases (show w a ≤ w z from high last).eq_or_lt with h|h
  · have atEnd : IsMaxOn w (Icc 0 a) a := fun _ ht => (high ht).trans_eq h.symm
    exact fun _ ht => e.to_peak cw cf v nn last atEnd (h0.trans_eq h.symm) ht
  have link := (back hz high h (left_mem_Icc.mpr hz.2)).symm.trans
    (e.to_peak cw cf v nn hz high h0 (right_mem_Icc.mpr hz.1))
  intro t ht
  rcases le_total t z with l|l
  · exact e.to_peak cw cf v nn hz high h0 ⟨ht.1,l⟩
  exact (back hz high h ⟨l,ht.2⟩).trans link

end Matheron.Chord
