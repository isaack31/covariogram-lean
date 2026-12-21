import MixedRatio
import Mathlib.Tactic.LinearCombination

/-! Counting finite sets of vertices from two projected chord identities.
The input records endpoint coefficients and interior derivative jumps,
without specifying the number or the directions of the edges. -/
open Set Polynomial
noncomputable section
namespace Matheron.Boundary.Mixed

private theorem left_edge {t q b c : ℝ} (ht : 0 ≤ t) (hq : 0 ≤ q) (hb : q ≤ b)
    (live : t = 0 → 0 < q) (hc : c < 0) :
    (-C (t+2)*X+C q)*(C t*X+C b) ≠ C c*(C (t+2)*X+C q) := by
  intro eq
  have v := congrArg (eval 0) eq
  have w := congrArg (eval 1) eq
  have z := congrArg (eval (-1)) eq
  simp only [eval_mul,eval_add,eval_neg,eval_C,eval_X,mul_zero,zero_add,mul_one] at v w z
  have zero : t*(t+2) = 0 := by linarith only [v,w,z]
  have pos := live ((mul_eq_zero.mp zero).resolve_right (by linarith))
  exact (mul_nonneg hq (hq.trans hb)).not_gt (v.trans_lt (mul_neg_of_neg_of_pos hc pos))

private theorem interior_edge {t q b c r : ℝ} (ht : 0 ≤ t) (hb : q ≤ b)
    (pos : 0 < b) (hr : r < 0) :
    C r*(C t*X+C b) ≠ C c*(C (t+2)*X+C q) := by
  intro eq
  have v := congrArg (eval 0) eq
  have w := congrArg (eval 1) eq
  simp only [eval_mul,eval_add,eval_C,eval_X,mul_zero,zero_add,mul_one] at v w
  have diff : 0 < (t+2)*b - t*q := by nlinarith [mul_le_mul_of_nonneg_left hb ht]
  apply mul_ne_zero hr.ne diff.ne'
  linear_combination (t+2+q)*v - q*w

/-- U represents the vertical thickening. V has its exponents shifted
down by one after horizontal thickening. The two coefficients at the
right endpoint are (t+2)X+q and tX+b. -/
structure PolygonRows (Γ : AddSubgroup ℝ) (W : Set ℝ) : Prop where
  rows : ∃ (U V : Coeff) (h t q b : ℝ),
    Ratio Γ U V ∧
    (∀ x, U x ≠ 0 ∨ V x ≠ 0 → x ≤ h) ∧ (∀ x ∈ W, U x ≠ 0) ∧
    0 ≤ t ∧ 0 ≤ q ∧ q ≤ b ∧ (t = 0 → 0 < q) ∧
    U h = C (t+2)*X+C q ∧ U (-h) = -C (t+2)*X+C q ∧ V h = C t*X+C b ∧
    (∀ x, U x ≠ 0 → -h ≤ x) ∧
    (∀ x ∈ Ioo (-h) h, U x ≠ 0 → 0 < b ∧ ∃ r < (0:ℝ), U x = C r) ∧
    (∀ x ∈ Ico (-h) h, V x ≠ 0 → ∃ c < (0:ℝ), V x = C c)

def halfGroup (Γ : AddSubgroup ℝ) : Set ℝ := (fun x : ℝ => x/2) '' (Γ : Set ℝ)

theorem PolygonRows.coordinates {Γ : AddSubgroup ℝ} {W : Set ℝ} (p : PolygonRows Γ W) :
    W ⊆ halfGroup Γ := by
  obtain ⟨U,V,h,t,q,b,ratio,high,used,ht,hq,hb,live,uh,ul,vh,low,mid,jump⟩ := p.rows
  obtain ⟨rel,fin⟩ := ratio.coefficients
  have all := rel.support fin high (by
    intro x hx ux vx
    obtain ⟨c,hc,vc⟩ := jump x ⟨low x ux,hx⟩ vx
    rw [vc,uh,vh]
    rcases (low x ux).eq_or_lt with he|lt
    · rw [← he,ul]
      exact left_edge ht hq hb live hc
    obtain ⟨pb,r,hr,ur⟩ := mid x ⟨lt,hx⟩ ux
    rw [ur]
    exact interior_edge ht hb pb hr)
  have nz : U (-h) ≠ 0 := by
    rw [ul]
    intro eq
    have v := congrArg (eval (-1)) eq
    simp at v
    linarith
  have twice := all (-h) (.inl nz)
  intro x hx
  have gap := all x (.inl (used x hx))
  exact ⟨_,Γ.sub_mem twice (Γ.add_mem gap gap),by ring⟩

/-- If the two lists of frequencies come from fixed countable groups,
the finite vertex sets, hence also the polygons they span, are countable. -/
theorem countable_vertices (A : Set (Set (ℝ × ℝ))) {Γ Δ : AddSubgroup ℝ}
    (c : (Γ : Set ℝ).Countable) (d : (Δ : Set ℝ).Countable)
    (test : ∀ T ∈ A, T.Finite ∧ PolygonRows Γ (Prod.fst '' T) ∧ PolygonRows Δ (Prod.snd '' T)) :
    A.Countable := by
  let S := halfGroup Γ ×ˢ halfGroup Δ
  have few : S.Countable := (c.image _).prod (d.image _)
  let : Countable S := few.to_subtype
  refine ((Set.Countable.ofPred_finite (α := S)).image (fun T => Subtype.val '' T)).mono ?_
  intro T ht
  obtain ⟨fin,p,q⟩ := test T ht
  have sub : T ⊆ S := fun z hz =>
    ⟨p.coordinates ⟨z,hz,rfl⟩,q.coordinates ⟨z,hz,rfl⟩⟩
  refine ⟨Subtype.val ⁻¹' T,fin.preimage Subtype.val_injective.injOn,?_⟩
  ext z
  exact ⟨by rintro ⟨x,hx,rfl⟩; exact hx,fun hz => ⟨⟨z,sub hz⟩,hz,rfl⟩⟩

end Matheron.Boundary.Mixed
