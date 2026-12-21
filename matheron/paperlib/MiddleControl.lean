import SlabIntegral
import CapWindows

/-! A uniform estimate on the actual complex exponential integrals.
The body, exponent and height are chosen before the cutting depth. -/
open Set MeasureTheory Filter Real
open scoped Topology
noncomputable section
namespace Matheron.Contact.Tangential

structure SlabChart where
  body : Set Chart
  exponent : Chart →ᴬ[ℝ] ℂ

structure SlabChart.Valid (A : SlabChart) (W q C L : ℝ) : Prop where
  compact : IsCompact A.body
  convex : Convex ℝ A.body
  spans : ∀ x ∈ Icc 0 W, (section5 A.body x).Nonempty
  bounded : ∀ z ∈ A.body, ‖A.exponent z‖ ≤ L
  size : ∀ x, 1 ≤ depth W x → volume.real (section5 A.body x) ≤ C*(depth W x)^q

def SlabChart.value (A : SlabChart) (W R : ℝ) :=
  pairedBlock A.body (complexWeight A.exponent) W R

variable {A : SlabChart} {W q C L R : ℝ}

private theorem SlabChart.Valid.weighted (v : A.Valid W q C L)
    (hc : 0 ≤ C) (hR : π ≤ R) (wide : 2*R+2*π ≤ W) (hq : q < 1)
    {g : Chart → ℝ} (f : GoodWeight A.body (weightCeiling L) g) :
    ‖pairedBlock A.body (fun z => g z) W R‖ ≤ edgeCost q * (weightCeiling L*C) * R^(q-1) := by
  obtain ⟨cg,conc,bd⟩ := f
  have pos : ∀ z ∈ A.body, 0 ≤ g z := fun z hz => zero_le_one.trans (bd z hz).1
  have m : 0 ≤ weightCeiling L := by
    obtain ⟨y,hy⟩ := v.spans 0 ⟨le_rfl,by linarith [pi_pos]⟩
    exact zero_le_one.trans ((bd (0,y) hy).1.trans (bd (0,y) hy).2)
  rw [pairedBlock,block_eq v.compact cg pos (show R ≤ W-R by linarith [pi_pos]),
    block_eq v.compact cg pos (show R+π ≤ W-R-π by linarith)]
  refine lifted_middle (compact_under v.compact cg) (convex_under conc)
    (fun x hx => under_spans pos (v.spans x hx)) (mul_nonneg m hc) hR wide hq ?_
  intro x hx
  rw [mul_assoc]
  exact (density_under_le v.compact cg pos (fun z hz => (bd z hz).2) x).trans
    (mul_le_mul_of_nonneg_left (v.size x (by linarith [pi_gt_three])) m)

theorem SlabChart.Valid.bound (v : A.Valid W q C L)
    (hc : 0 ≤ C) (hR : π ≤ R) (wide : 2*R+2*π ≤ W) (hq : q < 1) :
    ‖A.value W R‖ ≤ 4 * (edgeCost q * (weightCeiling L*C)) * R^(q-1) := by
  obtain ⟨g₀,g₁,g₂,h₀,h₁,h₂,eq⟩ := exponential_weights v.convex v.bounded
  have b₀ := v.weighted hc hR wide hq h₀
  have b₁ := v.weighted hc hR wide hq h₁
  have b₂ := v.weighted hc hR wide hq h₂
  rw [value,paired_split (G := complexWeight A.exponent) v.compact h₀.1 h₁.1 h₂.1 eq]
  have h : ‖(1-Complex.I)‖ ≤ 2 := (norm_sub_le _ _).trans (by norm_num)
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) b₂).trans ?_)
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul]
  exact (add_le_add (add_le_add (mul_le_mul h b₀ (norm_nonneg _) (by norm_num)) b₁)
    le_rfl).trans (le_of_eq (by ring))

variable {ι : Type*} {l : Filter ι} {r : Window ι → ℂ × ℂ}

def MiddleControl (l : Filter ι) (r : Window ι → ℂ × ℂ) : Prop :=
  ∃ q C L : ℝ, q < 1 ∧ 0 ≤ C ∧ ∃ (W : ι → ℝ) (A B : ι → SlabChart), ∀ᶠ w in windows l,
    let i := w.2.2
    2*w.1+2*π ≤ W i ∧ (A i).Valid (W i) q C L ∧ (B i).Valid (W i) q C L ∧
      r w = ((A i).value (W i) w.1,(B i).value (W i) w.1)

theorem MiddleControl.limit (h : MiddleControl l r) :
    Tendsto r (windows l) (𝓝 0) := by
  obtain ⟨q,C,L,hq,hc,W,A,B,ev⟩ := h
  have large : Tendsto (fun w : Window ι => w.1) (windows l) atTop := by
    intro s hs
    change ∀ᶠ R : ℝ in atTop, ∀ᶠ _ : ℝ in atTop, ∀ᶠ _ in l, R ∈ s
    exact (show ∀ᶠ R in atTop, R ∈ s from hs).mono fun _ e =>
      Eventually.of_forall fun _ => Eventually.of_forall fun _ => e
  have small := ((tendsto_rpow_neg_atTop (sub_pos.mpr hq)).comp large).const_mul (4 * (edgeCost q * (weightCeiling L*C)))
  rw [mul_zero,neg_sub] at small
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun w => norm_nonneg _) ?_ small
  filter_upwards [ev,large.eventually (eventually_ge_atTop π)] with w hw hR
  obtain ⟨wide,v,u,e⟩ := hw
  rw [e,Prod.norm_mk]
  exact max_le (v.bound hc hR wide hq) (u.bound hc hR wide hq)

end Matheron.Contact.Tangential
