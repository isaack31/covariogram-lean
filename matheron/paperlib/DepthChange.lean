import ContactScalings

/-! Calibration of depth by the imaginary frequency. The strict bend
is retained even if the calibration constant is arbitrarily small. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {D : Set X} {n : X} {δ M a γ C u : ℝ} {h l : ℕ → ℝ} {d : ChordSides}
    {A : SideChart D n δ M} {B : SideChart D (-n) δ M}

private theorem rescale_concave {f : ℝ → ℝ} (cc : ConcaveOn ℝ (Ioi 0) f) (p : 0 < γ) :
    ConcaveOn ℝ (Ioi 0) (fun u => f (u/γ)) := by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy r s pr ps sum
  simp only [smul_eq_mul,add_div,mul_div_assoc]
  exact cc.2 (div_pos hx p) (div_pos hy p) pr ps sum

def ChordSides.rescale (d : ChordSides) (p : 0 < γ) : ChordSides where
  left t := d.left (t/γ)
  right t := d.right (t/γ)
  lc := rescale_concave d.lc p
  rc := rescale_concave d.rc p
  ln := fun _ h => d.ln _ (div_pos h p)
  rn := fun _ h => d.rn _ (div_pos h p)

private theorem shrink {f : ℝ → ℝ} (cc : ConcaveOn ℝ (Ioi 0) f)
    (nn : ∀ t > 0, 0 ≤ f t) (p : 0 < γ) (le : γ ≤ 1) :
    γ * f (1/γ) ≤ f 1 := by
  have lim : Tendsto (fun t : ℝ => γ*(1/γ)+(1-γ)*t) (𝓝[>] 0) (𝓝 1) := by
    have e : Continuous (fun t : ℝ => γ*(1/γ)+(1-γ)*t) := by fun_prop
    simpa [p.ne'] using e.continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  refine ge_of_tendsto
    (((cc.continuousOn isOpen_Ioi).continuousAt (Ioi_mem_nhds one_pos)).tendsto.comp lim) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h := cc.2 (show 1/γ ∈ Ioi 0 from div_pos one_pos p) ht p.le
    (sub_nonneg.mpr le) (add_sub_cancel _ _)
  exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr le) (nn t ht))).trans h

theorem ChordSides.rescale_bend (p : 0 < γ) (le : γ ≤ 1) (pu : 0 < u)
    (bend : u*(d.left 1+d.right 1) < d.left u+d.right u) :
    let b := d.rescale p
    (u*γ)*(b.left 1+b.right 1) < b.left (u*γ)+b.right (u*γ) := by
  dsimp only [rescale]
  rw [mul_div_cancel_right₀ _ p.ne',mul_assoc,mul_add γ]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (add_le_add (shrink d.lc d.ln p le) (shrink d.rc d.rn p le)) pu.le) bend

theorem ChordSides.rescale_envelope (p : 0 < γ) (le : γ ≤ 1) (pc : 0 < C)
    (env : ∀ t > 0, d.left t+d.right t ≤ chordEnvelope C t) (t : ℝ) (pt : 0 < t) :
    (d.rescale p).left t + (d.rescale p).right t ≤ chordEnvelope (C/γ^((8:ℝ)/9)) t := by
  refine (env _ (div_pos pt p)).trans ?_
  have q : 0 < γ^((8:ℝ)/9) := Real.rpow_pos_of_pos p _
  rw [chordEnvelope,chordEnvelope,Real.div_rpow pt.le p.le,div_mul_eq_mul_div,mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) pc.le
  · rw [le_div_iff₀ q,one_mul]
    exact (Real.rpow_le_one p.le le (by norm_num : (0:ℝ) ≤ 8/9)).trans (le_max_left _ _)
  exact div_le_div_of_nonneg_right (le_max_right _ _) q.le

theorem ChordPair.rescale (pair : ChordPair A B a h l d) (p : 0 < γ) :
    ChordPair A B a (fun j => h j/γ) l (d.rescale p) := by
  have sc := pair.scales
  refine ⟨⟨fun j => div_pos (sc.height j) p,sc.width,by simpa using sc.small.div_const γ,
    sc.narrow,?_⟩,?_,?_⟩
  · have t := sc.ratio.div_const γ
    rw [zero_div] at t
    exact t.congr fun j => div_right_comm _ _ _
  · intro u pu
    simpa only [div_mul_eq_mul_div,mul_div_assoc,ChordSides.rescale] using
      pair.first (u/γ) (div_pos pu p)
  intro u pu
  simpa only [ChordSides.rescale,div_mul_eq_mul_div,mul_div_assoc,mul_assoc] using
    pair.second (u/γ) (div_pos pu p)

theorem ChordPair.subseq (pair : ChordPair A B a h l d) {k : ℕ → ℕ} (mono : StrictMono k) :
    ChordPair A B a (h ∘ k) (l ∘ k) d := by
  have late := mono.tendsto_atTop
  have sc := pair.scales
  exact ⟨⟨fun _ => sc.height _,fun _ => sc.width _,sc.small.comp late,sc.narrow.comp late,
      sc.ratio.comp late⟩,
    fun u pu => ⟨(pair.first u pu).1.comp late,(pair.first u pu).2.comp late⟩,
    fun u pu => ⟨(pair.second u pu).1.comp late,(pair.second u pu).2.comp late⟩⟩

end Matheron.Contact
