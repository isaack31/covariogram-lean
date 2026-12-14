import HorizontalArea

open Set Module MeasureTheory
open scoped Pointwise
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {P : Set E₆} {p z : E₆ →ₗ[ℝ] Base} {C : Set Base} {r : Base → ℝ}

/-- The vertical diameter ignores the translating centre. -/
private theorem heights (H : Sections P p z C r) (c : Template C) :
    ∃ b : ℝ, 0 < b ∧ ∀ x ∈ p '' P, ∃ d : ℝ,
      height '' planeSection P p z x = Icc (d - b*r x) (d + b*r x) := by
  obtain ⟨a,ha,h⟩ := normalize_shape c.compact c.convex c.full c.sym
  refine ⟨2*a,by positivity,?_⟩
  intro x hx
  obtain ⟨l,d,e⟩ := H x hx
  have j : planeSection P p z x = {d} + (a*r x) • (a⁻¹ • C) := by
    rw [smul_smul,show a*r x*a⁻¹ = r x by field_simp,e]
  exact ⟨height d,by rw [mul_assoc];exact height_section h (mul_nonneg ha.le l) rfl j⟩

private theorem combine (v : Convex ℝ P) {x y : Base} {u w a b : ℝ}
    (i : u ∈ height '' planeSection P p z x) (j : w ∈ height '' planeSection P p z y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ab : a+b = 1) :
    a*u+b*w ∈ height '' planeSection P p z (a • x + b • y) := by
  obtain ⟨_,⟨m,⟨hm,rfl⟩,rfl⟩,rfl⟩ := i
  obtain ⟨_,⟨n,⟨hn,rfl⟩,rfl⟩,rfl⟩ := j
  exact ⟨_,⟨_,⟨v hm hn ha hb ab,by simp⟩,rfl⟩,by simp⟩

theorem Sections.concave (H : Sections P p z C r) (c : Template C) (v : Convex ℝ P) :
    ConcaveOn ℝ (p '' P) r := by
  obtain ⟨b,hb,h⟩ := heights H c
  refine ⟨v.linear_image p,?_⟩
  intro x hx y hy s t hs ht st
  obtain ⟨u,i⟩ := h x hx
  obtain ⟨w,j⟩ := h y hy
  obtain ⟨d,k⟩ := h _ (v.linear_image p hx hy hs ht st)
  have ex := mul_nonneg hb.le (H x hx).1
  have ey := mul_nonneg hb.le (H y hy).1
  have mix {u w : ℝ} := combine (u := u) (w := w) (a := s) (b := t) (p := p) (z := z) (x := x) (y := y) v
  have high := mix (u := u+b*r x) (w := w+b*r y)
    (by rw [i];exact right_mem_Icc.mpr (by linarith))
    (by rw [j];exact right_mem_Icc.mpr (by linarith)) hs ht st
  have low := mix (u := u-b*r x) (w := w-b*r y)
    (by rw [i];exact left_mem_Icc.mpr (by linarith))
    (by rw [j];exact left_mem_Icc.mpr (by linarith)) hs ht st
  rw [k] at high low
  simp only [smul_eq_mul]
  apply le_of_mul_le_mul_left _ hb
  linarith only [high.2,low.1]

end Matheron.Fibre.Modes.Horizontal
