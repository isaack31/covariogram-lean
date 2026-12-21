import SharedLines
import EdgeLaw

/-! A probability sharing transform zeros with a rectangle in every
direction that sees a horizontal segment sits on the horizontal edges.
The rectangle and the segment may be translated independently. -/
open Set MeasureTheory Filter
noncomputable section
namespace Matheron.Boundary
local notation "Pair" => ℝ × ℝ
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] {T C : Set Y}
    {μ : Measure ↥(frontier T)}

variable [IsProbabilityMeasure μ]

private theorem square_edges (kt : IsCompact T) (e : Y ≃L[ℝ] Pair) (c : Pair)
    (shape : (fun y => e y - c) '' T = unitSquare)
    (wide : ∃ p ∈ C, ∃ q ∈ C, (e p).1 ≠ (e q).1 ∧ (e p).2 = (e q).2)
    (zero : ∀ ξ : Y →L[ℝ] ℝ, (∃ p ∈ C, ∃ q ∈ C, ξ p ≠ ξ q) →
      ∃ z : ℂ, (∫ y in T, Complex.exp (z * ξ y)) = 0 ∧
        (∫ y : ↥(frontier T), Complex.exp (z * ξ y) ∂μ) = 0) :
    ∀ᵐ z : ↥(frontier T) ∂μ, (e z - c).2 = 0 ∨ (e z - c).2 = 1 := by
  let : CompactSpace ↥(frontier T) :=
    isCompact_iff_compactSpace.mp (kt.of_isClosed_subset isClosed_frontier kt.isClosed.frontier_subset)
  let x (p : ↥(frontier T)) := (e p - c).1
  let y (p : ↥(frontier T)) := (e p - c).2
  have bound (p : ↥(frontier T)) : y p ∈ Icc (0:ℝ) 1 := by
    have mem : e p - c ∈ unitSquare := shape ▸ mem_image_of_mem _ (kt.isClosed.frontier_subset p.2)
    exact mem.2
  have edge (p : ↥(frontier T)) : x p = 0 ∨ x p = 1 ∨ y p = 0 ∨ y p = 1 := by
    simpa only [x,y,Complex.ofReal_eq_zero,Complex.ofReal_eq_one] using square_edge kt e c shape p
  let F (a b : ℂ) := ∫ p, Complex.exp (a*x p + b*y p) ∂μ
  refine horizontal_edges (μ := μ) (x := x) (y := y) (by unfold x; fun_prop)
    (by unfold y; fun_prop) bound edge F (fun _ _ => rfl) ?_
  obtain ⟨p,hp,q,hq,dx,dy⟩ := wide
  intro r
  have sep : 1*(e p).1+r*(e p).2 ≠ 1*(e q).1+r*(e q).2 := by
    rw [one_mul,one_mul,dy]
    exact fun eq => dx (add_right_cancel eq)
  obtain ⟨z,hz,hg⟩ := square_hits kt e c shape zero 1 r ⟨p,hp,q,hq,sep⟩
  simp only [Complex.ofReal_one,mul_one] at hz hg
  exact ⟨z,hz,hg⟩

private def axisScale {r : ℝ} (pr : 0 < r) : ℝ ≃L[ℝ] ℝ where
  toFun x := x / (2*r)
  invFun x := x * (2*r)
  map_add' x y := add_div x y _
  map_smul' t x := by change t*x / (2*r) = t*(x/(2*r)); rw [mul_div_assoc]
  left_inv x := div_mul_cancel₀ _ (by positivity)
  right_inv x := mul_div_cancel_right₀ _ (by positivity)
  continuous_toFun := continuous_id.div_const _
  continuous_invFun := continuous_id.mul continuous_const

private theorem scale_interval {r : ℝ} (pr : 0 < r) (x : ℝ) :
    x ∈ Icc (-r) r ↔ axisScale pr (x - -r) ∈ Icc (0:ℝ) 1 := by
  change -r ≤ x ∧ x ≤ r ↔ 0 ≤ (x - -r)/(2*r) ∧ (x - -r)/(2*r) ≤ 1
  have pd : 0 < 2*r := by positivity
  rw [le_div_iff₀ pd,div_le_iff₀ pd,zero_mul,one_mul]
  constructor <;> rintro ⟨l,h⟩ <;> constructor <;> linarith

theorem box_edges {a b : ℝ} (kt : IsCompact T) (e : Y ≃L[ℝ] Pair)
    (d : Y) (pa : 0 < a) (pb : 0 < b)
    (shape : (fun z => e (z+d)) '' T = Icc (-a) a ×ˢ Icc (-b) b)
    (wide : ∃ p ∈ C, ∃ q ∈ C, (e p).1 ≠ (e q).1 ∧ (e p).2 = (e q).2)
    (zero : ∀ ξ : Y →L[ℝ] ℝ, (∃ p ∈ C, ∃ q ∈ C, ξ p ≠ ξ q) →
      ∃ z : ℂ, (∫ y in T, Complex.exp (z * ξ y)) = 0 ∧
        (∫ y : ↥(frontier T), Complex.exp (z * ξ y) ∂μ) = 0) :
    ∀ᵐ z : ↥(frontier T) ∂μ, |(e ((z : Y)+d)).2| = b := by
  let s := (axisScale pa).prodCongr (axisScale pb)
  let f := e.trans s
  let c := s (-a,-b) - f d
  have coords (z : Y) : f z - c = s (e (z+d) - (-a,-b)) := by
    calc
      _ = f z + f d - s (-a,-b) := by unfold c; abel
      _ = _ := by simp only [map_sub,map_add,f,ContinuousLinearEquiv.trans_apply]
  have mem (z : Y) : z ∈ T ↔ f z - c ∈ unitSquare := by
    have h : z ∈ T ↔ e (z+d) ∈ Icc (-a) a ×ˢ Icc (-b) b := by
      rw [← shape]
      constructor
      · exact fun hz => ⟨z,hz,rfl⟩
      rintro ⟨w,hw,eq⟩
      exact add_right_cancel (e.injective eq) ▸ hw
    rw [coords]
    exact h.trans (and_congr (scale_interval pa _) (scale_interval pb _))
  have sq : (fun z => f z - c) '' T = unitSquare := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact (mem z).mp hz
    intro w hw
    have eq : f (f.symm (w+c)) - c = w := by rw [f.apply_symm_apply,add_sub_cancel_right]
    exact ⟨_,(mem (f.symm (w+c))).mpr (by rwa [eq]),eq⟩
  obtain ⟨p,hp,q,hq,dx,dy⟩ := wide
  have sep : ∃ u ∈ C, ∃ v ∈ C, (f u).1 ≠ (f v).1 ∧ (f u).2 = (f v).2 :=
    ⟨p,hp,q,hq,(axisScale pa).injective.ne dx,congrArg (axisScale pb) dy⟩
  filter_upwards [square_edges kt f c sq sep zero] with z hz
  rw [coords] at hz
  let y := (e ((z : Y)+d)).2
  change (y - -b)/(2*b) = 0 ∨ (y - -b)/(2*b) = 1 at hz
  change |y| = b
  have nz : 2*b ≠ 0 := by positivity
  rcases hz with h|h
  · rw [div_eq_iff nz,zero_mul] at h
    rw [sub_eq_zero.mp h,abs_neg,abs_of_pos pb]
  rw [div_eq_iff nz,one_mul] at h
  rw [show y = b by linarith,abs_of_pos pb]

end Matheron.Boundary
