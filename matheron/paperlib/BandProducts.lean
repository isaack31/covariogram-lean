import EulerBands
import ReflectedProducts

/-! Exhaust a product supported on one pair of imaginary points per
open band. Finite truncations keep the signs together. -/
open Filter Finset Matheron.Liu
open scoped Real Topology
noncomputable section
namespace Matheron.DoubleTilt

def imaginary (t : ℝ) : ℂ := Complex.I * ↑(π*t)

def InBands (r : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, (n:ℝ) + 1 < r n ∧ r n < (n:ℝ) + 2

def sites (r : ℕ → ℝ) (N : ℕ) :=
  ((range N).image fun j => imaginary (r j)) ∪
  ((range N).image fun j => -imaginary (r j))

variable {r : ℕ → ℝ}

theorem InBands.pos (h : InBands r) (j : ℕ) : 0 < r j := by
  exact lt_trans (by positivity) (h j).1

theorem InBands.injective (h : InBands r) : Function.Injective r := by
  apply StrictMono.injective
  intro i j hij
  have le : (i:ℝ) + 1 ≤ j := by exact_mod_cast (show i + 1 ≤ j from hij)
  linarith [(h i).2,(h j).1]

theorem imaginary_im (x : ℝ) : (imaginary x).im = π*x := by simp [imaginary]

theorem imaginary_injective : Function.Injective imaginary := by
  intro a b eq
  have e := congrArg Complex.im eq
  rw [imaginary_im,imaginary_im] at e
  exact mul_left_cancel₀ Real.pi_pos.ne' e

theorem sites_re {z : ℂ} {n : ℕ} (h : z ∈ sites r n) : z.re = 0 := by
  simp only [sites,mem_union,mem_image] at h
  rcases h with ⟨i,_,rfl⟩|⟨i,_,rfl⟩ <;> simp [imaginary]

theorem InBands.prod (h : InBands r) (f : ℂ → ℝ) (N : ℕ) :
    (∏ a ∈ sites r N, f a) =
      ∏ j ∈ range N, f (imaginary (r j)) * f (-imaginary (r j)) := by
  have inj : Function.Injective (fun i => imaginary (r i)) := imaginary_injective.comp h.injective
  have dis : Disjoint ((range N).image fun j => imaginary (r j))
      ((range N).image fun j => -imaginary (r j)) := by
    refine disjoint_left.mpr ?_
    intro z hz hm
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    obtain ⟨j,_,e⟩ := mem_image.mp hm
    have eq := congrArg Complex.im e
    rw [Complex.neg_im,imaginary_im,imaginary_im] at eq
    linarith [mul_pos Real.pi_pos (h.pos i),mul_pos Real.pi_pos (h.pos j)]
  rw [sites,prod_union dis,prod_image inj.injOn,prod_image,prod_mul_distrib]
  exact fun _ _ _ _ e => inj (neg_injective e)

theorem InBands.limit {f : ℂ → ℝ} {a : ℝ} (h : InBands r) (prod : HasProd f a)
    (support : ∀ z, f z ≠ 1 → ∃ j, z = imaginary (r j) ∨ z = -imaginary (r j)) :
    Tendsto (fun n => ∏ j ∈ range n, f (imaginary (r j)) * f (-imaginary (r j)))
      atTop (𝓝 a) := by
  intro u hu
  obtain ⟨s,hs⟩ := eventually_atTop.1 (show ∀ᶠ s in (atTop : Filter (Finset ℂ)), (∏ z ∈ s, f z) ∈ u from prod hu)
  have ev : ∀ᶠ n in atTop, ∀ z ∈ s, z ∉ sites r n → f z = 1 := by
    refine (eventually_all_finset s).mpr fun z _ => ?_
    by_cases hz : f z = 1
    · exact Eventually.of_forall fun _ _ => hz
    obtain ⟨j,hit⟩ := support z hz
    filter_upwards [eventually_gt_atTop j] with n hn
    intro miss
    apply (miss ?_).elim
    rcases hit with rfl|rfl
    · exact mem_union_left _ (mem_image_of_mem _ (mem_range.mpr hn))
    exact mem_union_right _ (mem_image_of_mem _ (mem_range.mpr hn))
  refine ev.mono fun n hn => ?_
  change (∏ j ∈ range n, f (imaginary (r j)) * f (-imaginary (r j))) ∈ u
  rw [← h.prod,prod_subset (show sites r n ⊆ sites r n ∪ s from subset_union_left) (fun z hz no =>
    hn z ((mem_union.mp hz).resolve_left no) no)]
  exact hs _ subset_union_right

theorem norm_pair_imaginary (x t : ℝ) :
    ‖pairBase (imaginary x)⁻¹ t‖ = band t x := by
  have eq : pairBase (imaginary x)⁻¹ t = (band t x : ℂ) := by
    rw [pairBase,mul_comm (1 - _),← sq_sub_sq,one_pow,mul_pow,inv_pow,imaginary,mul_pow,Complex.I_sq]
    simp only [band,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_pow,
      Complex.ofReal_inv,Complex.ofReal_mul,div_eq_mul_inv,neg_mul,
      one_mul,inv_neg,sub_neg_eq_add]
    ring
  rw [eq,Complex.norm_real,Real.norm_of_nonneg (band_pos _ _).le]

end Matheron.DoubleTilt
