import DiagonalChart
import ProfileMajor
import AxisUpper

/-! Scale the sheared diagonal to [−1,1], keeping x as the fibre
coordinate. The central length is at most 2 and the length at s=1
is at least 1, exactly the inequality used by the tent comparison. -/
open Set MeasureTheory Real Matheron.FourRays Matheron.Corner
open scoped Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "Pair" => ℝ × ℝ
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : Set E} {μ : E ≃L[ℝ] Pair} {c b d v θ : ℝ}

private theorem normalize_diagonal (body : Body T) (sym : -T = T) (e : E ≃L[ℝ] Pair) :
    ∃ (H : ℝ) (g : E ≃L[ℝ] Pair), 0 < H ∧ IsGreatest ((fun p => (e p).1) '' T) H ∧
      (∀ p, (g p).1 = (e p).1/H) ∧ (∀ p, (g p).2 = (e p).2) ∧ Panel (g '' T) := by
  obtain ⟨h,_,charts⟩ := support_charts body sym e
  obtain ⟨ph,att,u,axis,proj⟩ := charts 0
  simp only [cos_zero,sin_zero,one_mul,zero_mul,add_zero] at att axis
  let g := e.trans (projectionChart 0 (h 0) ph.ne')
  have fst (p : E) : (g p).1 = (e p).1/h 0 := by
    change (cos 0*(e p).1+sin 0*(e p).2)/h 0 = _
    simp
  have snd (p : E) : (g p).2 = (e p).2 := by
    change cos 0*(e p).2-sin 0*(e p).1 = _
    simp
  refine ⟨h 0,g,ph,att,fst,snd,body.compact.image g.continuous,
    body.convex.linear_image g.toLinearEquiv.toLinearMap,image_neg sym g,?_⟩
  rw [← proj,image_image,image_image]
  simp only [fst,axis]

private theorem center_gap {e g : E ≃L[ℝ] Pair} {H : ℝ}
    (strip : DiagonalStrip (e '' T) c b d v) (fst : ∀ p, (g p).1 = (e p).1/H)
    (snd : ∀ p, (g p).2 = (e p).2) (P : Panel (g '' T)) :
    width (g '' T) 0 ≤ 2*width (g '' T) (1/H) := by
  have low {x : ℝ} (hx : x^2+(1-x)^2 ≤ 1) : (1/H,x) ∈ g '' T := by
    obtain ⟨p,hp,eq⟩ := strip.disk 1 x hx
    exact ⟨p,hp,Prod.ext (by rw [fst,eq]) (by rw [snd,eq])⟩
  have u := P.bound (low (x := 1) (by norm_num)) (low (x := 0) (by norm_num))
  have a : width (g '' T) 0 / 2 ≤ 1 := by
    apply half_width_bound zero_le_one
    rintro x ⟨p,hp,h⟩
    rw [← show (g p).2 = x from congrArg Prod.snd h,snd]
    exact (strip.sides _ _ ⟨p,hp,rfl⟩).1
  linarith only [a,u]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem diagonal_upper (body : Body T) (sym : -T = T) (e : E ≃L[ℝ] Pair)
    (axis : ∀ p, (e p).1 = (cos θ*(μ p).1 + sin θ*(μ p).2)/(√2/2))
    (strip : DiagonalStrip (e '' T) c b d v)
    (guard : ∀ p ∈ T, (3.32/(√2/2))*(cos θ*(μ p).1+sin θ*(μ p).2) < 2*π) :
    (areaRay T μ (rayDir θ) (3.32/(√2/2))).re ≤ 0 := by
  obtain ⟨H,g,ph,att,fst,snd,P⟩ := normalize_diagonal body sym e
  have hs : 1.414 ≤ H := by
    obtain ⟨p,hp,h⟩ := strip.disk 1.414 0.707 (by norm_num)
    exact att.2 ⟨p,hp,congrArg Prod.fst h⟩
  have hx : 1/H ∈ Ico (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_iff₀ ph).mpr (by linarith only [hs])⟩
  have hi : 3.32*H < 2*π := by
    obtain ⟨p,hp,h⟩ := att.1
    change (e p).1 = H at h
    rw [← h,axis,← mul_div_assoc]
    have u := guard p hp
    rwa [div_mul_eq_mul_div] at u
  have sign : profileRay (width (g '' T)) (3.32*H) ≤ 0 :=
    profile_major (P.concave.subset (Icc_subset_Icc (by norm_num) le_rfl) (convex_Icc _ _))
      P.decreasing (fun _ _ => measureReal_nonneg) hx (center_gap strip fst snd P)
      (by linarith only [hs]) hi (by field_simp)
  have lin (p) : (g p).1 = (cos θ*(μ p).1+sin θ*(μ p).2)/(√2/2*H) := by
    rw [fst,axis]
    field_simp
  obtain ⟨a,pa,eq⟩ := area_chart body g lin
  specialize eq (3.32*H)
  rw [mul_div_mul_right _ _ ph.ne',P.transform,← Complex.ofReal_mul] at eq
  rw [eq,Complex.ofReal_re]
  exact mul_nonpos_of_nonneg_of_nonpos pa.le sign

end Matheron.Boundary
