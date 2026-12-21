import ClosedPhase

/-! A height cut after a bounded tilt is a closed interval. Once the cut
contains a pair of support points, its width changes slowly with height. -/
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Matheron.Contact

def tiltCut (J : Set ℝ) (φ : ℝ → ℝ) (t R : ℝ) := {x | x ∈ J ∧ φ x - t*x ≤ R}

namespace SupportedPhase
variable (p : SupportedPhase) {t R T D u : ℝ} {n : ℕ}

/-- The bound is common to all slopes in the prescribed range. -/
theorem tilt_bounded (T R : ℝ) : ∃ M > 0, ∀ t : ℝ, |t| ≤ T →
    tiltCut p.domain p.φ t R ⊆ Icc (-M) M := by
  let c (s : ℝ) := R - p.φ (p.atSlope s) + s*p.atSlope s
  refine ⟨max 1 (max (c (T+1)) (c (-T-1))),lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
  intro t ht x hx
  have b (s : ℝ) : (s-t)*x ≤ c s := by
    unfold c
    linarith only [p.support s _ hx.1,hx.2]
  rcases le_total 0 x with h|h
  · have e := mul_nonneg (sub_nonneg.mpr (abs_le.mp ht).2) h
    have H : x ≤ c (T+1) := by linarith only [b (T+1),e]
    exact abs_le.mp ((abs_of_nonneg h).le.trans
      (H.trans ((le_max_left _ _).trans (le_max_right _ _))))
  · have e := mul_nonneg (sub_nonneg.mpr (abs_le.mp ht).1) (neg_nonneg.mpr h)
    have H : -x ≤ c (-T-1) := by linarith only [b (-T-1),e]
    exact abs_le.mp ((abs_of_nonpos h).le.trans
      (H.trans ((le_max_right _ _).trans (le_max_right _ _))))

theorem tilt_compact (cl : p.ClosedCuts) (t R : ℝ) :
    IsCompact (tiltCut p.domain p.φ t R) := by
  obtain ⟨_,_,h⟩ := p.tilt_bounded |t| R
  exact isCompact_Icc.of_isClosed_subset (cl t R) (h t le_rfl)

theorem tilt_interval (cl : p.ClosedCuts) (h : (tiltCut p.domain p.φ t R).Nonempty) :
    ∃ l r, l ≤ r ∧ tiltCut p.domain p.φ t R = Icc l r := by
  have k := p.tilt_compact cl t R
  have cv : ConvexOn ℝ p.domain (fun x => p.φ x - t*x) := by
    refine ⟨p.convex.1,fun x hx y hy a b ha hb e => ?_⟩
    have hxy := p.convex.2 hx hy ha hb e
    simp only [smul_eq_mul] at hxy ⊢
    linarith only [hxy]
  exact ⟨_,_,csInf_le_csSup h k.bddBelow k.bddAbove,
    eq_Icc_csInf_csSup_of_connected_bdd_closed ⟨h,(cv.convex_le R).isPreconnected⟩
      k.bddBelow k.bddAbove k.isClosed⟩

def covers (n : ℕ) (t R : ℝ) : Prop :=
  p.atSlope (-(n:ℝ)^3) ∈ tiltCut p.domain p.φ t R ∧
  p.atSlope ((n:ℝ)^3) ∈ tiltCut p.domain p.φ t R

theorem covers_large (n : ℕ) (T : ℝ) :
    ∀ᶠ R in atTop, ∀ t : ℝ, |t| ≤ T → p.covers n t R := by
  let B (s : ℝ) := p.φ (p.atSlope s) + T * |p.atSlope s|
  filter_upwards [eventually_ge_atTop (B (-(n:ℝ)^3)),eventually_ge_atTop (B ((n:ℝ)^3))]
    with R l r t ht
  have e (s : ℝ) (h : B s ≤ R) : p.atSlope s ∈ tiltCut p.domain p.φ t R := by
    have z : -(t*p.atSlope s) ≤ T * |p.atSlope s| := (neg_le_abs (t*p.atSlope s)).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ht (abs_nonneg _))
    exact ⟨p.mem s,by unfold B at h; linarith only [z,h]⟩
  exact ⟨e _ l,e _ r⟩

theorem covers.more (h : p.covers n t R) (hu : 0 ≤ u) : p.covers n t (R+u) :=
  ⟨⟨h.1.1,h.1.2.trans (le_add_of_nonneg_right hu)⟩,
   ⟨h.2.1,h.2.2.trans (le_add_of_nonneg_right hu)⟩⟩

theorem tilt_width (cl : p.ClosedCuts) (h : p.covers n t R) (hu : 0 < u)
    (d : 0 < D) (gap : |t|+D ≤ (n:ℝ)^3) :
    |volume.real (tiltCut p.domain p.φ t (R+u)) -
      volume.real (tiltCut p.domain p.φ t R)| ≤ 2*(u/D) := by
  obtain ⟨l,r,lr,e⟩ := p.tilt_interval cl ⟨_,h.1⟩
  obtain ⟨L,S,LS,f⟩ := p.tilt_interval cl ⟨_,(covers.more p h hu.le).1⟩
  have hl := h.1
  have hr := h.2
  rw [e] at hl hr
  have sub : Icc l r ⊆ Icc L S := by
    rw [← e,← f]
    exact fun x hx => ⟨hx.1,hx.2.trans (le_add_of_nonneg_right hu.le)⟩
  have le := (sub (left_mem_Icc.mpr lr)).1
  have ge := (sub (right_mem_Icc.mpr lr)).2
  have mL : L ∈ tiltCut p.domain p.φ t (R+u) := f.symm ▸ left_mem_Icc.mpr LS
  have mS : S ∈ tiltCut p.domain p.φ t (R+u) := f.symm ▸ right_mem_Icc.mpr LS
  have δ := div_pos hu d
  have eq := mul_div_cancel₀ u d.ne'
  have right : S - u/D ≤ r := by
    by_contra! a
    have x := sub_lt_self S δ
    have mem : S-u/D ∈ p.domain :=
      p.convex.1.ordConnected.out mL.1 mS.1 ⟨le.trans (lr.trans a.le),x.le⟩
    have slope := (le_div_iff₀ (sub_pos.mpr x)).mp
      (p.above mem mS.1 (hr.2.trans a.le) x)
    have b : S-u/D ∈ tiltCut p.domain p.φ t R :=
      ⟨mem,by linarith only [mS.2,slope,eq,
        mul_le_mul_of_nonneg_right ((add_le_add (le_abs_self t) le_rfl).trans gap) δ.le]⟩
    rw [e] at b
    exact a.not_ge b.2
  have left : l ≤ L + u/D := by
    by_contra! a
    have x := lt_add_of_pos_right L δ
    have mem : L+u/D ∈ p.domain :=
      p.convex.1.ordConnected.out mL.1 mS.1 ⟨x.le,a.le.trans (lr.trans ge)⟩
    have slope := (div_le_iff₀ (sub_pos.mpr x)).mp
      (p.below mL.1 mem x (a.le.trans hl.1))
    have b : L+u/D ∈ tiltCut p.domain p.φ t R :=
      ⟨mem,by linarith only [mL.2,slope,eq,
        mul_le_mul_of_nonneg_right ((add_le_add (neg_le_abs t) le_rfl).trans gap) δ.le]⟩
    rw [e] at b
    exact a.not_ge b.1
  rw [e,f,Real.volume_real_Icc_of_le lr,Real.volume_real_Icc_of_le LS,abs_le]
  constructor <;> linarith

end SupportedPhase
end Matheron.Contact
