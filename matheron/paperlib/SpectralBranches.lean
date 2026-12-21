import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Tactic.Linarith

/-! Gluing analytic zero branches and reading off the support ratio.
Radii are in units of π. The bounds allow equality at either endpoint. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Spectrum

/-- An analytic graph covered pointwise by countably many analytic
graphs agrees with one graph on the entire connected open set. -/
theorem one_branch {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Countable ι] {U : Set E} (op : IsOpen U) (conn : IsConnected U)
    {f : E → F} {g : ι → E → F} (a : AnalyticOnNhd ℝ f U)
    (b : ∀ i, AnalyticOnNhd ℝ (g i) U) (cover : ∀ x ∈ U, ∃ i, f x = g i x) :
    ∃ i, EqOn f (g i) U := by
  let : Nonempty U := conn.nonempty.to_subtype
  let : BaireSpace U := op.baireSpace
  let S (i : ι) := {x : U | f x = g i x}
  have closed (i : ι) : IsClosed (S i) :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp a.continuousOn)
      (continuousOn_iff_continuous_domRestrict.mp (b i).continuousOn)
  have all : ⋃ i, S i = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr (cover x x.property)
  obtain ⟨i,x,hx⟩ := nonempty_interior_of_iUnion_of_closed closed all
  refine ⟨i,a.eqOn_of_preconnected_of_eventuallyEq (b i) conn.isPreconnected x.property ?_⟩
  have nb := (op.isOpenMap_subtype_val _ isOpen_interior).mem_nhds
    (mem_image_of_mem Subtype.val hx)
  filter_upwards [nb] with _ hy
  obtain ⟨y,hy,rfl⟩ := hy
  exact interior_subset hy

/-- Profiles with one frequency in each consecutive unit band after
multiplication by the support function. No simplicity at the endpoints
is needed for the comparison argument. -/
structure Bands {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (h : E → ℝ) where
  r : ℕ → E → ℝ
  pos : ∀ u ∈ U, 0 < h u
  analytic : ∀ n, AnalyticOnNhd ℝ (r n) U
  bounds : ∀ (n : ℕ) u, u ∈ U → (n : ℝ) + 1 ≤ r n u * h u ∧ r n u * h u ≤ (n : ℝ) + 2

namespace Bands
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {h k l : E → ℝ}

private theorem ratio_le (a : Bands U h) (b : Bands U k)
    (many : ∃ᶠ n in atTop, ∃ j, EqOn (a.r n) (b.r j) U)
    {u v : E} (hu : u ∈ U) (hv : v ∈ U) : k u / h u ≤ k v / h v := by
  let s := k u / h u
  let t := k v / h v
  have ps : 0 < s := div_pos (b.pos u hu) (a.pos u hu)
  have pt : 0 < t := div_pos (b.pos v hv) (a.pos v hv)
  by_contra! gt
  have diff : 0 < s - t := sub_pos.mpr gt
  obtain ⟨N,hN⟩ := exists_nat_gt ((1 + 2*t) / (s - t))
  obtain ⟨n,⟨j,same⟩,large⟩ := (many.and_eventually (eventually_ge_atTop N)).exists
  have big := (div_lt_iff₀ diff).mp (hN.trans_le (Nat.cast_le.mpr large))
  have p := mul_le_mul_of_nonneg_right (a.bounds n u hu).1 ps.le
  have q := mul_le_mul_of_nonneg_right (a.bounds n v hv).2 pt.le
  have cancel (x) (hx : x ∈ U) : a.r n x * h x * (k x / h x) = b.r j x * k x := by
    rw [same hx, mul_assoc, mul_div_cancel₀ _ (a.pos x hx).ne']
  rw [cancel _ hu] at p
  rw [cancel _ hv] at q
  linarith only [p,q,big,ps,(b.bounds j u hu).2,(b.bounds j v hv).1]

theorem proportional (a : Bands U h) (b : Bands U k)
    (many : ∃ᶠ n in atTop, ∃ j, EqOn (a.r n) (b.r j) U) (ne : U.Nonempty) :
    ∃ c : ℝ, 0 < c ∧ ∀ u ∈ U, k u = c * h u := by
  obtain ⟨v,hv⟩ := ne
  refine ⟨k v / h v,div_pos (b.pos v hv) (a.pos v hv),fun u hu => ?_⟩
  exact (div_eq_iff (a.pos u hu).ne').mp
    (le_antisymm (a.ratio_le b many hu hv) (a.ratio_le b many hv hu))

theorem match_branch [CompleteSpace E] (a : Bands U h) (b : Bands U k) (c : Bands U l)
    (op : IsOpen U) (conn : IsConnected U)
    (cover : ∀ n u, u ∈ U → (∃ j, a.r n u = b.r j u) ∨ ∃ j, a.r n u = c.r j u) (n : ℕ) :
    (∃ j, EqOn (a.r n) (b.r j) U) ∨ ∃ j, EqOn (a.r n) (c.r j) U := by
  have ana : ∀ i, AnalyticOnNhd ℝ (Sum.elim b.r c.r i) U := by
    rintro (j|j)
    · exact b.analytic j
    · exact c.analytic j
  obtain ⟨i,hi⟩ := one_branch op conn (a.analytic n) ana (by
    intro u hu
    rcases cover n u hu with ⟨j,hj⟩|⟨j,hj⟩
    · exact ⟨Sum.inl j,hj⟩
    · exact ⟨Sum.inr j,hj⟩)
  cases i with
  | inl j => exact Or.inl ⟨j,hi⟩
  | inr j => exact Or.inr ⟨j,hi⟩

/-- The factor containing the zero is allowed to vary with both the
index and the direction. -/
theorem alternative [CompleteSpace E] (a : Bands U h) (b : Bands U k) (c : Bands U l)
    (op : IsOpen U) (conn : IsConnected U)
    (cover : ∀ n u, u ∈ U → (∃ j, a.r n u = b.r j u) ∨ ∃ j, a.r n u = c.r j u) :
    (∃ s : ℝ, 0 < s ∧ ∀ u ∈ U, k u = s * h u) ∨
    (∃ s : ℝ, 0 < s ∧ ∀ u ∈ U, l u = s * h u) := by
  have pick := a.match_branch b c op conn cover
  have often : ∃ᶠ n in atTop, (∃ j, EqOn (a.r n) (b.r j) U) ∨ ∃ j, EqOn (a.r n) (c.r j) U :=
    (Eventually.of_forall pick).frequently
  rcases frequently_or_distrib.mp often with h₁|h₂
  · exact Or.inl (a.proportional b h₁ conn.nonempty)
  · exact Or.inr (a.proportional c h₂ conn.nonempty)

end Bands
end Matheron.Spectrum
