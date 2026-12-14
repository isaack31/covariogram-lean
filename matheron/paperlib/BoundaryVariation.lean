import BoundaryArea

open Set Module MeasureTheory ConvexBody Filter
open scoped Pointwise Topology ENNReal
noncomputable section
namespace Matheron.Boundary
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Minkowski interpolation between a level and its reflection. -/
def blend {Y : Type} [AddCommGroup Y] [Module ℝ Y] (J : Set Y) (t : ℝ) := (1-t) • J + t • (-J)

private theorem quadratic (J : Set Plane) (k : IsCompact J) (v : Convex ℝ J)
    {t : ℝ} (ht : 0 ≤ t) (lt : t ≤ 1) :
    volume.real (blend J t) - volume.real J =
      4*t*(1-t)*(volume.real (mid J) - volume.real J) := by
  rcases J.eq_empty_or_nonempty with e|n
  · simp [e,blend,mid]
  let K : ConvexBody Plane := ⟨J,v,k,n⟩
  have comm (A B : ConvexBody Plane) :
      mixedQuermassintegral 0 A B = mixedQuermassintegral 0 B A := by
    rw [mixedQuermassintegral_def,mixedQuermassintegral_def,
      ← mixedVolume_comp_perm _ (Equiv.swap (0 : Fin 2) 1)]
    congr 1
    funext r
    fin_cases r <;> rfl
  have diag (A : ConvexBody Plane) :
      mixedQuermassintegral 0 A A = volume.real (A : Set Plane) := by
    rw [mixedQuermassintegral_self,quermassintegralMixed_zero (by decide)]
  have split (A : ConvexBody Plane) {r : ℝ} (hr : 0 ≤ r) (lr : r ≤ 1) :
      mixedQuermassintegral 0 A ((1-r) • K + r • (-K)) =
        (1-r)*mixedQuermassintegral 0 A K + r*mixedQuermassintegral 0 A (-K) := by
    rw [mixedQuermassintegral_add_right (by decide),
      mixedQuermassintegral_smul_right (by decide) (sub_nonneg.mpr lr),
      mixedQuermassintegral_smul_right (by decide) hr]
  have e {r : ℝ} (hr : 0 ≤ r) (lr : r ≤ 1) :
      volume.real (blend J r) =
        (1-r)*((1-r)*volume.real J + r*mixedQuermassintegral 0 K (-K)) +
          r*((1-r)*mixedQuermassintegral 0 K (-K)+r*volume.real J) := by
    let B := (1-r) • K + r • (-K)
    have neg : volume.real ((-K : ConvexBody Plane) : Set Plane) = volume.real J := by
      rw [coe_neg,measureReal_def,Measure.measure_neg]
      rfl
    change volume.real (B : Set Plane) = _
    rw [← diag B,split B hr lr,comm B K,comm B (-K),split K hr lr,split (-K) hr lr,
      comm (-K) K,diag K,diag (-K),neg]
    rfl
  rw [e ht lt,show mid J = blend J (1/2) from rfl,e (by norm_num) (by norm_num)]
  ring

private theorem scale_gain {J : Set Plane} (k : IsCompact J) (v : Convex ℝ J)
    {t : ℝ} (ht : 0 ≤ t) (lt : t ≤ 1) :
    volume (blend J t) - volume J =
      ENNReal.ofReal (4*t*(1-t)) * (volume (mid J) - volume J) := by
  have fin (s) : volume (blend J s) ≠ ∞ :=
    ((k.smul (1-s)).add (k.neg.smul s)).measure_lt_top.ne
  have sub (s) : volume (blend J s) - volume J =
      ENNReal.ofReal (volume.real (blend J s) - volume.real J) := by
    rw [ENNReal.ofReal_sub _ measureReal_nonneg,measureReal_def,measureReal_def,
      ENNReal.ofReal_toReal (fin s),ENNReal.ofReal_toReal k.measure_lt_top.ne]
  rw [sub t,quadratic J k v ht lt,ENNReal.ofReal_mul (by
    have := sub_nonneg.mpr lt
    positivity),show mid J = blend J (1/2) from rfl,sub (1/2)]

/-- Reduce the infinitesimal comparison to a midpoint comparison.
V is the volume in excess of the constant layer. -/
theorem gain_zero_of_variation {J : ℝ → Set Plane} (k : ∀ s, IsCompact (J s))
    (v : ∀ s, Convex ℝ (J s)) {c : ℝ} {V : ℝ → ℝ} {d : ℝ}
    (der : HasDerivWithinAt V d (Ioi 0) 0) (hd : d ≤ 0)
    (layer : ∀ t ∈ Ioo (0:ℝ) 1,
      (∫⁻ s in Ioi c, volume (blend (J s) t) - volume (J s)) ≤ ENNReal.ofReal (V t - V 0)) :
    (∫⁻ s in Ioi c, volume (mid (J s)) - volume (J s)) = 0 := by
  by_contra ne
  obtain ⟨a,_,ha,le⟩ := ENNReal.lt_iff_exists_real_btwn.mp (pos_iff_ne_zero.mpr ne)
  have pa := ENNReal.ofReal_pos.mp ha
  have tend := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ) ∉ Ioi 0)).mp der
  have sm : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1/2 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,lt,u⟩ := (pos.and (sm.and (tend.eventually
    (gt_mem_nhds (hd.trans_lt pa))))).exists
  have lt1 : t < 1 := by linarith
  have b := layer t ⟨ht,lt1⟩
  simp_rw [scale_gain (k _) (v _) ht.le lt1.le] at b
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at b
  have p : 0 < 4*t*(1-t) := by have := sub_pos.mpr lt1; positivity
  have r := (mul_le_mul_of_nonneg_left le.le
    (show 0 ≤ ENNReal.ofReal (4*t*(1-t)) from bot_le)).trans b
  rw [← ENNReal.ofReal_mul p.le] at r
  have q := ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr (mul_pos p pa)).trans_le r)
  have lower := (ENNReal.ofReal_le_ofReal_iff q.le).mp r
  rw [slope_def_field,sub_zero,div_lt_iff₀ ht] at u
  nlinarith [mul_pos (mul_pos ht pa) (show 0 < 1-2*t by linarith)]

end Matheron.Boundary
