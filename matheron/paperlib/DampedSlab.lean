import MiddleControl
import DampedTail

/-! The real part of the large frequency is kept out of the affine
perturbation. The same constant works for every nonnegative rate. -/
open Set MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace Matheron.Contact.Tangential
variable {A : SlabChart} {W q C L R a : ℝ}

def SlabChart.dampedValue (A : SlabChart) (a W R : ℝ) :=
  pairedBlock A.body (fun z => (damp a z.1 : ℂ) * complexWeight A.exponent z) W R

@[simp] theorem SlabChart.dampedValue_zero (A : SlabChart) (W R : ℝ) :
    A.dampedValue 0 W R = A.value W R := by
  simp [dampedValue,damp,value]

private theorem SlabChart.Valid.damped_weight (v : A.Valid W q C L) (ha : 0 ≤ a)
    (hc : 0 ≤ C) (hR : 2*π ≤ R) (wide : 2*R+2*π ≤ W) (hq : q < 1)
    {g : Chart → ℝ} (f : GoodWeight A.body (weightCeiling L) g) :
    ‖pairedBlock A.body (fun z => ↑(damp a z.1 * g z)) W R‖ ≤ edgeCost q * (6*(weightCeiling L*C)) * R^(q-1) := by
  obtain ⟨cg,conc,bd⟩ := f
  have pos : ∀ z ∈ A.body, 0 ≤ g z := fun z hz => zero_le_one.trans (bd z hz).1
  have m : 0 ≤ weightCeiling L := by
    obtain ⟨y,hy⟩ := v.spans 0 ⟨le_rfl,by linarith [pi_pos]⟩
    exact zero_le_one.trans ((bd (0,y) hy).1.trans (bd (0,y) hy).2)
  let f (z : Chart) := damp a z.1 * g z
  have cf : Continuous f := by unfold f damp; fun_prop
  have pf (z) (hz : z ∈ A.body) : 0 ≤ f z := mul_nonneg (exp_pos _).le (pos z hz)
  let K := under A.body g
  have eq : density (under A.body f) = fun x => damp a x * volumeRoot K x^6 := by
    funext x
    rw [volumeRoot_power,density_under v.compact cf pf,density_under v.compact cg pos,
      ← integral_const_mul]
  have i := density_integrable (compact_under v.compact cf)
  rw [eq] at i
  rw [pairedBlock,block_eq v.compact cf pf (show R ≤ W-R by linarith [pi_pos]),
    block_eq v.compact cf pf (show R+π ≤ W-R-π by linarith),eq]
  refine (lifted_root (compact_under v.compact cg) (convex_under conc)
    (fun x hx => under_spans pos (v.spans x hx))).damped_middle ha i (mul_nonneg m hc)
      hR wide hq ?_
  intro x hx
  rw [volumeRoot_power]
  rw [mul_assoc]
  exact (density_under_le v.compact cg pos (fun z hz => (bd z hz).2) x).trans
    (mul_le_mul_of_nonneg_left (v.size x (by linarith [pi_gt_three])) m)

theorem SlabChart.Valid.damped_bound (v : A.Valid W q C L) (ha : 0 ≤ a)
    (hc : 0 ≤ C) (hR : 2*π ≤ R) (wide : 2*R+2*π ≤ W) (hq : q < 1) :
    ‖A.dampedValue a W R‖ ≤ 4 * (edgeCost q * (6*(weightCeiling L*C))) * R^(q-1) := by
  obtain ⟨g₀,g₁,g₂,h₀,h₁,h₂,eq⟩ := exponential_weights v.convex v.bounded
  have b₀ := v.damped_weight ha hc hR wide hq h₀
  have b₁ := v.damped_weight ha hc hR wide hq h₁
  have b₂ := v.damped_weight ha hc hR wide hq h₂
  let m (g : Chart → ℝ) (z : Chart) := damp a z.1 * g z
  have cm (g : Chart → ℝ) (c : Continuous g) : Continuous (m g) := by unfold m damp; fun_prop
  have split (z : Chart) : (damp a z.1 : ℂ) * complexWeight A.exponent z =
      (1-Complex.I) * (m g₀ z:ℂ) + Complex.I * (m g₁ z:ℂ) - (m g₂ z:ℂ) := by
    simp only [m,Complex.ofReal_mul,complexWeight,eq]
    ring
  rw [dampedValue,paired_split v.compact (cm _ h₀.1) (cm _ h₁.1) (cm _ h₂.1) split]
  have h : ‖(1-Complex.I)‖ ≤ 2 := (norm_sub_le _ _).trans (by norm_num)
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) b₂).trans ?_)
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul]
  exact (add_le_add (add_le_add (mul_le_mul h b₀ (norm_nonneg _) (by norm_num)) b₁)
    le_rfl).trans (le_of_eq (by ring))

end Matheron.Contact.Tangential
