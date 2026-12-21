import StripLength

/-! In a fixed chart the same metric factor converts length to
tangential displacement on both bodies. The error tends to zero as
the interval of slopes shrinks to a single slope. -/
open Set MeasureTheory Metric
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace Matheron.Contact.ArcChart
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {D : Set X} {A : ArcChart} {s t x δ : ℝ}

def scale (x : ℝ) : ℝ := Real.sqrt (1 + x^2)

theorem one_le_scale (x : ℝ) : 1 ≤ scale x := by
  unfold scale
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  linarith [sq_nonneg x]

private theorem scale_bounds {d u L : ℝ} (pos : 0 ≤ L) (sq : L^2 = u^2 + d^2)
    (close : |d-x*u| ≤ δ * |u|) (ep : 0 < δ) :
    scale x * |u| ≤ (1+δ)*L ∧ L ≤ (1+δ)*(scale x * |u|) := by
  have s := one_le_scale x
  have sc : scale x ^ 2 = 1+x^2 := Real.sq_sqrt (by positivity)
  have h : (scale x * |u|)^2 = u^2+(x*u)^2 := by rw [mul_pow,sc,sq_abs]; ring
  have hu : |u| ≤ L := (sq_le_sq₀ (abs_nonneg _) pos).mp (by
    rw [sq_abs,sq]; linarith [sq_nonneg d])
  have hd : |d| ≤ L := (sq_le_sq₀ (abs_nonneg _) pos).mp (by
    rw [sq_abs,sq]; linarith [sq_nonneg u])
  have hv : |x*u| ≤ scale x * |u| := (sq_le_sq₀ (abs_nonneg _)
    ((abs_nonneg u).trans (le_mul_of_one_le_left (abs_nonneg _) s))).mp (by
      rw [sq_abs,h]; linarith [sq_nonneg u])
  have pv := (abs_nonneg u).trans (le_mul_of_one_le_left (abs_nonneg _) s)
  have k := abs_sub_abs_le_abs_sub d (x*u)
  have j := abs_sub_abs_le_abs_sub (x*u) d
  rw [abs_sub_comm (x*u)] at j
  have a : |x*u| ≤ |d| + δ * L := by
    linarith only [j,close,mul_le_mul_of_nonneg_left hu ep.le]
  have c : |d| ≤ |x*u| + δ * (scale x * |u|) := by
    linarith only [k,close,mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg u) s) ep.le]
  constructor
  · have e := pow_le_pow_left₀ (abs_nonneg _) a 2
    rw [sq_abs,add_sq,sq_abs] at e
    apply (sq_le_sq₀ pv (by positivity)).mp
    nlinarith only [h,sq,e,mul_le_mul_of_nonneg_right hd (mul_nonneg ep.le pos)]
  · have e := pow_le_pow_left₀ (abs_nonneg _) c 2
    rw [sq_abs,add_sq,sq_abs] at e
    apply (sq_le_sq₀ pos (mul_nonneg (by positivity) pv)).mp
    nlinarith only [h,sq,e,mul_le_mul_of_nonneg_right hv (mul_nonneg ep.le pv)]

private theorem strip_bounds (zero : A.q = 0) (ep : 0 < δ)
    (near : ∀ r ∈ Ioo s t, |r-x| ≤ δ)
    (y : X) (hy : y ∈ A.strip D s t) (z : X) (hz : z ∈ A.strip D s t) :
    let f := fun w => scale x * A.abscissa w
    dist (f y) (f z) ≤ (1+δ)*dist y z ∧ dist y z ≤ (1+δ)*dist (f y) (f z) := by
  dsimp only
  rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg (zero_le_one.trans (one_le_scale x))]
  have e := A.dist_sq y z
  rw [zero,zero_mul,sub_zero] at e
  apply scale_bounds dist_nonneg e _ ep
  obtain ⟨iy,u,hu,sup⟩ := hy
  obtain ⟨iz,v,hv,sup'⟩ := hz
  have bound (w : ℝ) (hw : w ∈ Ioo s t) :
      |(w-x)*(A.abscissa y-A.abscissa z)| ≤ δ * |A.abscissa y-A.abscissa z| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (near w hw) (abs_nonneg _)
  exact abs_le.mpr ⟨by linarith only [sup' y iy,(abs_le.mp (bound v hv)).1],
    by linarith only [sup z iz,(abs_le.mp (bound u hu)).2]⟩

private theorem scaled_length {S : Set X} {f : X → ℝ} {a b k : ℝ} (ab : a ≤ b) (pk : 0 ≤ k)
    (lo : Ioo a b ⊆ f '' S) (hi : f '' S ⊆ Icc a b)
    (bi : ∀ y ∈ S, ∀ z ∈ S, dist (f y) (f z) ≤ k * dist y z ∧
      dist y z ≤ k * dist (f y) (f z)) :
    (μH[1] S).toReal ≤ k*(b-a) ∧ b-a ≤ k*(μH[1] S).toReal := by
  let c : ℝ≥0 := ⟨k,pk⟩
  have inj : InjOn f S := by
    intro y hy z hz eq
    have h := (bi y hy z hz).2
    rw [eq,dist_self,mul_zero] at h
    exact dist_le_zero.mp h
  have hf : LipschitzOnWith c f S :=
    LipschitzOnWith.of_dist_le_mul fun y hy z hz => (bi y hy z hz).1
  have hg : LipschitzOnWith c (Function.invFunOn f S) (f '' S) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
    rw [inj.leftInvOn_invFunOn hy,inj.leftInvOn_invFunOn hz]
    exact (bi y hy z hz).2
  have len : μH[1] (f '' S) = ENNReal.ofReal (b-a) := by
    rw [hausdorffMeasure_real]
    exact le_antisymm ((measure_mono hi).trans_eq Real.volume_Icc)
      (Real.volume_Ioo.symm.trans_le (measure_mono lo))
  have small := hg.hausdorffMeasure_image_le (d := 1) zero_le_one
  have large := hf.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [inj.leftInvOn_invFunOn.image_image,len,ENNReal.rpow_one] at small
  rw [len,ENNReal.rpow_one] at large
  have fin : (c : ℝ≥0∞) * ENNReal.ofReal (b-a) ≠ ⊤ := by finiteness
  have sfin := ne_top_of_le_ne_top fin small
  have l := ENNReal.toReal_mono fin small
  have u := ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) sfin) large
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal,ENNReal.toReal_ofReal (sub_nonneg.mpr ab)] at l u
  exact ⟨l,u⟩

theorem sharp_strip (k : IsCompact D) (cv : Convex ℝ D) (zero : A.q = 0)
    (ep : 0 < δ) (near : ∀ r ∈ Ioo s t, |r-x| ≤ δ)
    {a b : ℝ} (lt : s < t) (l : SupportsAt (A.coords '' D) a s)
    (r : SupportsAt (A.coords '' D) b t)
    (left : ∀ w, SupportsAt (A.coords '' D) w s → w ≤ a)
    (right : ∀ w, SupportsAt (A.coords '' D) w t → b ≤ w) :
    (μH[1] (A.strip D s t)).toReal ≤ (1+δ)*(scale x * (b-a)) ∧
    scale x * (b-a) ≤ (1+δ)*(μH[1] (A.strip D s t)).toReal := by
  obtain ⟨lo,hi⟩ := A.strip_interval k cv l r left right
  have p := zero_lt_one.trans_le (one_le_scale x)
  have ab := le_of_not_gt fun h => lt.not_ge (r.ordered l h)
  rw [mul_sub]
  apply scaled_length (mul_le_mul_of_nonneg_left ab p.le) (by positivity) _ _
    (strip_bounds zero ep near)
  · intro y hy
    obtain ⟨z,hz,e⟩ := lo (show y / scale x ∈ Ioo a b from
      ⟨(lt_div_iff₀' p).mpr hy.1,(div_lt_iff₀' p).mpr hy.2⟩)
    exact ⟨z,hz,by dsimp only; rw [e,mul_div_cancel₀ _ p.ne']⟩
  · rintro _ ⟨y,hy,rfl⟩
    have m := hi (mem_image_of_mem _ hy)
    exact ⟨mul_le_mul_of_nonneg_left m.1 p.le,mul_le_mul_of_nonneg_left m.2 p.le⟩

end Matheron.Contact.ArcChart
