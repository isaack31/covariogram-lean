import GridDivisors
import FirstRows
import ChartLeading

/-! Interpolate before taking the tilt limit. For each pair of
orders the leading coefficients lie in a fixed finite span, even
when the nonzero orders change on an exceptional set of slopes. -/
open Set Filter Matheron.Boundary Matheron.Liu
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E₆ →L[ℝ] ℂ)
local notation "Coords" => ((X × X) × X)

variable {K : Set E₆} {p q : E₆} {f g : V → ℂ} {a b j w : V} {Z : V → ℂ}
  {D : ℕ} {ι : Type} {x : ι → ℂ}

private theorem interpolate_row {d l : ℕ}
    (along : ∀ s : ℂ, Along (recentered f p) (s • b) D)
    {Q : ι → ℂ → Polynomial ℂ}
    (rows : ∀ i, TiltRow K f g p q (a + x i • b) j l d w Z (Q i))
    (y : Fin (D+1) → ι) (inj : Function.Injective (x ∘ y)) (i : ι) (z : ℂ) :
    (Q i z).coeff l = ∑ n, (Lagrange.basis Finset.univ (x ∘ y) n).eval (x i) *
      (Q (y n) z).coeff l := by
  let c (n) := (Lagrange.basis Finset.univ (x ∘ y) n).eval (x i)
  suffices eq : Q i z = ∑ n, Polynomial.C (c n) * Q (y n) z by
    rw [eq,Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul,c]
  apply Polynomial.funext
  intro s
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_C_mul]
  refine tendsto_nhds_unique ((rows i).limit s z)
    ((tendsto_finsetSum Finset.univ fun n _ =>
      ((rows (y n)).limit s z).const_mul (c n)).congr' (Eventually.of_forall fun t => ?_))
  let m := (t:ℂ) • j
  let A := (t:ℂ)^d * Complex.exp (m (p+q)) / exponentialTransform K m
  obtain ⟨P,deg,poly⟩ := (along s).polynomial (s • a + z • w + m)
  have val (u : ℂ) : recentered f p (s • (a + u • b) + z • w + m) = P.eval u := by
    rw [smul_add,smul_comm s u,← poly]
    congr 1
    abel
  have sm : P.degree < ↑(Finset.univ : Finset (Fin (D+1))).card := by
    apply Polynomial.degree_le_natDegree.trans_lt
    rw [Finset.card_univ,Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le deg
  have h := congrArg (Polynomial.eval (x i)) (Lagrange.eq_interpolate inj.injOn sm)
  rw [Lagrange.interpolate_apply,Polynomial.eval_finsetSum] at h
  simp only [Polynomial.eval_C_mul,Function.comp_apply] at h
  change (∑ n, c n * (A * recentered f p (s • (a + x (y n) • b) + z • w + m))) =
    A * recentered f p (s • (a + x i • b) + z • w + m)
  simp_rw [val]
  rw [h,Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by unfold c; ring

/-- Count scales using only the zero inclusion. No multiplicity or
reflection assumption on the individual leading coefficients is needed. -/
theorem countable_row_scales
    (along : ∀ s : ℂ, Along (recentered f p) (s • b) D)
    (inj : Function.Injective x) {S : Set ℂ} (cs : S.Countable)
    (r : ι → ℝ) (pr : ∀ i, 0 < r i)
    (d l : ι → ℕ) (Q : ι → ℂ → Polynomial ℂ)
    (rows : ∀ i, TiltRow K f g p q (a + x i • b) j (l i) (d i) w Z (Q i))
    (nz : ∀ i, (Q i 0).coeff (l i) ≠ 0)
    (many : ∀ i, {z | (Q i z).coeff (l i) = 0}.Infinite)
    (zero : ∀ i z, (Q i z).coeff (l i) = 0 → z / r i ∈ S) :
    (range r).Countable := by
  classical
  let I (u : ℕ × ℕ) := {i | d i = u.1 ∧ l i = u.2}
  have sub : range r ⊆ ⋃ u, r '' I u := by
    rintro _ ⟨i,rfl⟩
    exact mem_iUnion.mpr ⟨(d i,l i),i,⟨rfl,rfl⟩,rfl⟩
  refine Countable.mono sub (countable_iUnion fun u => ?_)
  by_cases fin : (I u).Finite
  · exact (fin.image r).countable
  let e := (show (I u).Infinite from fin).natEmbedding
  let y (n : Fin (D+1)) := e n
  let B (i : ↥(I u)) := x i
  have byInj : Function.Injective (B ∘ y) :=
    inj.comp (Subtype.val_injective.comp (e.injective.comp Fin.val_injective))
  have same (i : ↥(I u)) : TiltRow K f g p q (a + B i • b) j u.2 u.1 w Z (Q i) := by
    rw [← i.property.1,← i.property.2]
    exact rows i
  let G (n : Fin (D+1)) (z _ : ℂ) := (Q (y n) z).coeff u.2
  have hol (n) : GridEntire (G n) := by
    have dh := (same (y n)).analytic u.2
    exact ⟨fun _ => dh,fun _ => differentiable_const _,
      fun c => dh.comp ((differentiable_const c).mul differentiable_id)⟩
  refine ((countable_gridScales cs G hol).image Complex.re).mono ?_
  rintro _ ⟨i,hi,rfl⟩
  let v : ↥(I u) := ⟨i,hi⟩
  let c (n) := (Lagrange.basis Finset.univ (B ∘ y) n).eval (x i)
  have idn (z : ℂ) : ∑ n, c n * G n z (r i) = (Q i z).coeff (l i) := by
    rw [hi.2]
    exact (interpolate_row along same y byInj v z).symm
  refine ⟨r i,⟨c,⟨0,by rw [idn]; exact nz i⟩,?_⟩,Complex.ofReal_re _⟩
  intro few
  apply many i
  refine (few.image (fun z => z*(r i:ℂ))).subset ?_
  intro z hz
  have div := div_mul_cancel₀ z (Complex.ofReal_ne_zero.mpr (pr i).ne')
  exact ⟨z/r i,⟨zero i z hz,by rw [div,idn]; exact hz⟩,div⟩

end Matheron.DoubleTilt
