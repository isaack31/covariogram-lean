import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! Newton's identities on a square-summable sequence, with one
label for each occurrence. All powers below are at least two. -/
open Finset Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact

def selection (b : ℕ → ℂ) (k : ℕ) (s : Finset ℕ) :=
  if s.card = k then ∏ i ∈ s, b i else 0

def elementary (b : ℕ → ℂ) (d k : ℕ) := ∑' s, selection b k s ^ d

open MvPolynomial in
theorem newton_eval (F : Finset ℕ) (b : ℕ → ℂ) (d k : ℕ) :
    (k : ℂ) * (∑ S ∈ F.powersetCard k, (∏ i ∈ S, b i)^d) =
      (-1 : ℂ)^(k+1) *
        ∑ a ∈ antidiagonal k with a.1 < k, (-1 : ℂ)^a.1 *
          (∑ S ∈ F.powersetCard a.1, (∏ i ∈ S, b i)^d) * (∑ i ∈ F, b i^(d*a.2)) := by
  classical
  let e : ↥F ↪ ℕ := ⟨Subtype.val,Subtype.val_injective⟩
  let v : ↥F → ℂ := fun i => b (e i)^d
  have he : (univ : Finset ↥F).map e = F := by ext i; simp [e]
  have E (j : ℕ) : aeval v (esymm ↥F ℂ j) =
        ∑ S ∈ F.powersetCard j, (∏ i ∈ S, b i)^d := by
    simp only [esymm,map_sum,map_prod,aeval_X]
    refine Eq.trans ?_ (congrArg
      (fun G : Finset ℕ => ∑ S ∈ G.powersetCard j, (∏ i ∈ S, b i)^d) he)
    rw [powersetCard_map,sum_map]
    refine sum_congr rfl fun S _ => ?_
    change (∏ i ∈ S, b (e i)^d) = (∏ i ∈ S.map e, b i)^d
    rw [prod_map,prod_pow]
  have P (j : ℕ) : aeval v (psum ↥F ℂ j) = ∑ i ∈ F, b i^(d*j) := by
    refine Eq.trans ?_ (congrArg (fun G : Finset ℕ => ∑ i ∈ G, b i^(d*j)) he)
    simp only [psum,map_sum,map_pow,aeval_X,sum_map,v,pow_mul]
  simpa only [map_mul,map_natCast,map_pow,map_neg,map_one,map_sum,E,P] using
    congrArg (aeval v) (MvPolynomial.mul_esymm_eq_sum ↥F ℂ k)

variable {b : ℕ → ℂ} {d : ℕ}

theorem powers_summable (hs : Summable (fun i => ‖b i‖ ^ 2)) (hd : 2 ≤ d) :
    Summable (fun i => ‖b i‖ ^ d) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    (hs.mul_left (((∑' i, ‖b i‖ ^ 2) + 1) ^ (d-2)))
  intro i
  have le : ‖b i‖ ≤ (∑' j, ‖b j‖ ^ 2) + 1 := by
    nlinarith [hs.le_tsum i (fun j _ => sq_nonneg ‖b j‖),sq_nonneg (‖b i‖ - 1)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) le (d-2)) (sq_nonneg ‖b i‖))
  rw [← pow_add,Nat.sub_add_cancel hd]

theorem elementary_limit (k : ℕ) (hs : Summable (fun i => ‖b i‖ ^ 2)) (hd : 2 ≤ d) :
    Tendsto (fun F : Finset ℕ => ∑ S ∈ F.powersetCard k, (∏ i ∈ S, b i)^d)
      atTop (𝓝 (elementary b d k)) := by
  have h : Summable (fun S : Finset ℕ => selection b k S ^ d) := by
    refine Summable.of_norm_bounded
      (summable_finsetProd_of_summable_nonneg (fun _ => by positivity)
        (powers_summable hs hd)) ?_
    intro S
    by_cases h : S.card = k
    · simp [selection,h,norm_prod,prod_pow]
    · simp only [selection,ite_eq_right h,zero_pow (show d ≠ 0 by omega),norm_zero]
      exact prod_nonneg fun _ _ => by positivity
  have hp : Tendsto (fun F : Finset ℕ => F.powerset) atTop atTop := by
    refine tendsto_atTop.2 fun A => ?_
    filter_upwards [eventually_ge_atTop (A.biUnion id)] with F hF
    intro S hS
    exact mem_powerset.mpr (subset_biUnion_of_mem id hS |>.trans hF)
  refine (h.hasSum.comp hp).congr' (Eventually.of_forall fun F => ?_)
  change (∑ S ∈ F.powerset, selection b k S ^ d) = _
  have e : F.powerset.filter (fun S => S.card = k) = F.powersetCard k := by
    ext S
    simp [Finset.mem_powersetCard]
  dsimp only
  rw [← e,sum_filter]
  apply sum_congr rfl
  intro S _
  simp [selection,ite_pow,zero_pow (show d ≠ 0 by omega)]

theorem infinite_newton (k : ℕ) (hs : Summable (fun i => ‖b i‖ ^ 2)) (hd : 2 ≤ d) :
    (k : ℂ) * elementary b d k = (-1 : ℂ)^(k+1) *
      ∑ a ∈ antidiagonal k with a.1 < k, (-1 : ℂ)^a.1 * elementary b d a.1 *
        (∑' i, b i ^ (d*a.2)) := by
  refine tendsto_nhds_unique ((elementary_limit k hs hd).const_mul (k:ℂ)) ?_
  simp_rw [newton_eval]
  apply Tendsto.const_mul
  refine tendsto_finsetSum _ fun a ha => ?_
  obtain ⟨mem,lt⟩ := mem_filter.mp ha
  have eq := Finset.mem_antidiagonal.mp mem
  have ge : 2 ≤ d * a.2 := hd.trans (Nat.le_mul_of_pos_right _ (by omega))
  have sp : Summable (fun i => b i ^ (d*a.2)) := by
    apply Summable.of_norm
    simpa only [norm_pow] using powers_summable hs ge
  exact ((elementary_limit a.1 hs hd).const_mul _).mul sp.hasSum

end Matheron.Contact
