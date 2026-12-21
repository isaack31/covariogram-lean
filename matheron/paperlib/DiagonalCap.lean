import DiagonalLower
import SliceWidths

/-! In coordinates (s,x)=(x+y,x), the length of a section of the
square is 2−s for 0 ≤ s ≤ 2. Only the cap above y=1 can add length. -/
open Set MeasureTheory Real Matheron.Fibre
noncomputable section
namespace Matheron.FourRays

variable {D : Set (ℝ × ℝ)} {c b d e : ℝ}

structure DiagonalStrip (D : Set (ℝ × ℝ)) (c b d e : ℝ) : Prop where
  normals : Normals c b d e
  disk : ∀ s x : ℝ, x^2+(s-x)^2 ≤ 1 → (s,x) ∈ D
  sides : ∀ s x : ℝ, (s,x) ∈ D → |x| ≤ 1 ∧ c*x+b*(s-x) ≤ 1 ∧ e*(s-x)-d*x ≤ 1

namespace DiagonalStrip

theorem support (p : DiagonalStrip D c b d e) {s x : ℝ} (mem : (s,x) ∈ D) : s ≤ 2 := by
  obtain ⟨a,l,_⟩ := p.sides s x mem
  have n := p.normals
  have b1 : 1 ≤ c+b := by nlinarith only [n.hc,n.hb,n.unit,mul_nonneg n.hc n.hb.le]
  have bc : c ≤ b := by
    have le : e ≤ 1 := by nlinarith only [n.other,sq_nonneg d]
    linarith only [(le_max_left _ _).trans n.gap,mul_le_mul_of_nonneg_left le n.hb.le,
      mul_nonneg n.hc n.hd]
  by_contra! h
  linarith only [l,b1,mul_lt_mul_of_pos_left h n.hb,
    mul_le_mul_of_nonneg_left (abs_le.mp a).2 (sub_nonneg.mpr bc)]

theorem disk_width (p : DiagonalStrip D c b d e) (k : IsCompact D) (s w : ℝ)
    (h : s^2+w^2 ≤ 2) : w ≤ width D s := by
  rcases le_or_gt w 0 with l|pos
  · exact l.trans measureReal_nonneg
  have sub : Icc ((s-w)/2) ((s+w)/2) ⊆ slice D s := by
    intro x hx
    apply p.disk
    have b : |2*x-s| ≤ w := abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    have sq := pow_le_pow_left₀ (abs_nonneg _) b 2
    rw [sq_abs] at sq
    linarith only [sq,h]
  have a := measureReal_mono (μ := volume) sub (slice_compact k s).measure_lt_top.ne
  rw [volume_real_Icc_of_le (by linarith only [pos])] at a
  unfold width
  linarith only [a]

theorem positive (p : DiagonalStrip D c b d e) (k : IsCompact D)
    (neg : ∀ v ∈ D, -v ∈ D) :
    0 < (∫ v in D, Complex.exp (↑((2.29:ℝ)*v.1)*Complex.I)).re := by
  have strip (v : ℝ × ℝ) (hv : v ∈ D) : |v.1| ≤ 2 :=
    abs_le.mpr ⟨neg_le.mp (p.support (neg v hv)),p.support hv⟩
  obtain ⟨hi,eq⟩ := Panel.strip_transform k neg zero_le_two strip 2.29
  obtain ⟨l,m,r,A,B,cap,roof⟩ := p.normals.cap
  obtain ⟨G,gi,gn,area,high⟩ := cap.budget
  rw [eq,Complex.ofReal_re]
  refine mul_pos zero_lt_two (diagonal_positive hi (p.disk_width k) gi gn area ?_)
  intro s hs
  have sub : slice D s ⊆ Icc (s-1-G s) 1 := by
    intro x hx
    obtain ⟨side,u,v⟩ := p.sides s x hx
    refine ⟨?_,(abs_le.mp side).2⟩
    rcases le_or_gt (s-x) 1 with h|h
    · linarith only [h,gn s]
    obtain ⟨a,b⟩ := roof x (s-x) h u v
    rw [show x+(s-x) = s by ring] at a b
    linarith only [high s _ (sub_pos.mpr h) a b]
  have c := measureReal_mono (μ := volume) sub (isCompact_Icc.measure_lt_top.ne)
  rw [volume_real_Icc_of_le (by linarith only [hs.2,gn s])] at c
  unfold width
  linarith only [c]

end DiagonalStrip
end Matheron.FourRays
