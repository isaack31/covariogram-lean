import BandProducts
import OrderQuotient

/-! Compare two entire factors with complementary sets of indices.
The radii in a given band may differ between the two directions. -/
open Filter Finset Matheron.Liu
open scoped Real Topology
noncomputable section
namespace Matheron.DoubleTilt

variable {f g : ℂ → ℂ} {r s : ℕ → ℝ}

def oppositePair (f : ℂ → ℂ) (t : ℝ) :=
  ‖f t * f (-(t:ℂ)) / (f 0)^2‖

def OnSites (f : ℂ → ℂ) (r : ℕ → ℝ) :=
  ∀ z, f z = 0 → ∃ j, z = imaginary (r j) ∨ z = -imaginary (r j)

def multiplicities (f : ℂ → ℂ) (x : ℝ) (k : ℕ) :=
  mult f (imaginary x) = k ∧ mult f (-imaginary x) = k

private theorem product_limit (ofn : OrderQuotient f) (df : Differentiable ℂ f)
    (nf : f 0 ≠ 0) (t : ℝ) :
    HasProd (fun a : ℂ => ‖pairBase a⁻¹ t‖ ^ mult f a) (oppositePair f t) := by
  obtain ⟨sm,c,h⟩ := ofn.hadamard df nf
  have prod : HasProd (fun a : ℂ => pairBase a⁻¹ t ^ mult f a)
      (canonical (mult f) t * canonical (mult f) (-(t:ℂ))) := by
    refine ((sm.prod t).mul (sm.prod (-(t:ℂ)))).congr_fun fun a => ?_
    rw [← mul_pow,factors_opposite]
  have eq : f t * f (-(t:ℂ)) / f 0 ^ 2 =
      canonical (mult f) t * canonical (mult f) (-(t:ℂ)) := by
    rw [h t,h (-(t:ℂ)),mul_mul_mul_comm,mul_mul_mul_comm (Complex.exp _),
      ← Complex.exp_add,mul_neg,add_neg_cancel,Complex.exp_zero,one_mul,← sq,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 nf)]
  unfold oppositePair
  rw [eq]
  have val : Tendsto (fun u : Finset ℂ => ∏ z ∈ u, pairBase z⁻¹ t ^ mult f z)
      atTop (𝓝 (canonical (mult f) t * canonical (mult f) (-(t:ℂ)))) := prod
  exact val.norm.congr (fun u => by simp only [norm_prod,norm_pow])

private def term (f : ℂ → ℂ) (t x : ℝ) :=
  band t x ^ mult f (imaginary x) * band t x ^ mult f (-imaginary x)

private theorem InBands.pair_limit (b : InBands r) (onr : OnSites f r) (ofn : OrderQuotient f)
    (df : Differentiable ℂ f) (nf : f 0 ≠ 0) (t : ℝ) :
    Tendsto (fun n => ∏ j ∈ range n, term f t (r j)) atTop (𝓝 (oppositePair f t)) := by
  have h := b.limit (product_limit ofn df nf t) (fun z hz => onr z
    (Classical.byContradiction fun e => hz (by rw [mult_off df e,pow_zero])))
  have opp (x : ℝ) : ‖pairBase (-imaginary x)⁻¹ t‖ = band t x := by
    rw [inv_neg,← norm_pair_imaginary,pairBase,pairBase,neg_mul,sub_neg_eq_add,← sub_eq_add_neg,mul_comm]
  simpa only [norm_pair_imaginary,opp,term] using h

/-- Each band occurs once in the mixed product, with both signs. -/
theorem complementary_bound (br : InBands r) (bs : InBands s)
    (fr : OnSites f r) (gs : OnSites g s)
    (ofn : OrderQuotient f) (df : Differentiable ℂ f) (nf : f 0 ≠ 0)
    (ogn : OrderQuotient g) (dg : Differentiable ℂ g) (ng : g 0 ≠ 0)
    (choice : ∀ j, (multiplicities f (r j) 1 ∧ multiplicities g (s j) 0) ∨
      (multiplicities f (r j) 0 ∧ multiplicities g (s j) 1))
    {t : ℝ} (ht : 0 < t) :
    oppositePair f t * oppositePair g t ≤ (Real.sinh t / t)^2 := by
  apply le_of_tendsto_of_tendsto' ((br.pair_limit fr ofn df nf t).mul
    (bs.pair_limit gs ogn dg ng t)) ((euler_limit ht).pow 2)
  intro n
  rw [← prod_mul_distrib,← prod_pow]
  refine prod_le_prod₀ ?_ ?_
  · intro j _
    unfold term
    have hr := band_pos t (r j)
    have hs := band_pos t (s j)
    positivity
  intro j _
  unfold term
  rcases choice j with ⟨⟨a,b⟩,⟨c,d⟩⟩|⟨⟨a,b⟩,⟨c,d⟩⟩
  · rw [a,b,c,d,pow_one,pow_zero,one_mul,mul_one,← sq]
    exact pow_le_pow_left₀ (band_pos _ _).le (band_le ht.le (by positivity) (br j).1.le) _
  rw [a,b,c,d,pow_one,pow_zero,one_mul,one_mul,← sq]
  exact pow_le_pow_left₀ (band_pos _ _).le (band_le ht.le (by positivity) (bs j).1.le) _

end Matheron.DoubleTilt
