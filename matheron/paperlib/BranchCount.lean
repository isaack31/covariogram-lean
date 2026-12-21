import SpectralBranches

/-! Counting analytic branches when one factor has strict bands. -/
open Set Filter
noncomputable section
namespace Matheron.Spectrum.Bands
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {h k l : E → ℝ}

private theorem tail_scale (a : Bands U h) (b : Bands U k)
    (strict : ∀ (n : ℕ) u, u ∈ U → (n:ℝ)+1 < a.r n u * h u)
    (all : ∀ᶠ n in atTop, ∃ j, EqOn (a.r n) (b.r j) U) (ne : U.Nonempty) :
    ∃ s : ℝ, 1 ≤ s ∧ ∀ u ∈ U, k u = s * h u := by
  obtain ⟨s,hs,eq⟩ := a.proportional b all.frequently ne
  refine ⟨s,?_,eq⟩
  obtain ⟨u,hu⟩ := ne
  obtain ⟨N,hN⟩ := eventually_atTop.1 all
  choose j same using fun n => hN (N+n) (Nat.le_add_right _ _)
  have inc : StrictMono j := by
    intro m n mn
    have low := strict (N+n) u hu
    have high := (a.bounds (N+m) u hu).2
    have lt : a.r (N+m) u < a.r (N+n) u := by
      apply lt_of_mul_lt_mul_right _ (a.pos u hu).le
      have step : ((N+m:ℕ):ℝ)+1 ≤ ((N+n:ℕ):ℝ) := by exact_mod_cast Nat.add_lt_add_left mn N
      linarith only [low,high,step]
    rw [same m hu,same n hu] at lt
    by_contra! hle
    rcases hle.eq_or_lt with e|e
    · exact lt.ne (congrArg (fun r => b.r r u) e.symm)
    have step : (j n:ℝ)+1 ≤ (j m:ℝ) := by exact_mod_cast e
    linarith only [(b.bounds (j n) u hu).2,(b.bounds (j m) u hu).1,step,
      mul_lt_mul_of_pos_right lt (b.pos u hu)]
  by_contra! small
  obtain ⟨n,large⟩ := exists_nat_gt (((N:ℝ)+2)*s/(1-s))
  have gap := (div_lt_iff₀ (sub_pos.mpr small)).mp large
  have rank : (n:ℝ) ≤ (j n:ℝ) := by exact_mod_cast inc.id_le n
  have low := (b.bounds (j n) u hu).1
  rw [← same n hu,eq u hu,mul_left_comm] at low
  have high := mul_le_mul_of_nonneg_left (a.bounds (N+n) u hu).2 hs.le
  rw [Nat.cast_add] at high
  linarith only [low,high,rank,gap]

/-- If all large indices go to one target, its scale cannot be
smaller. Otherwise both targets are proportional to the source. -/
theorem count_matches [CompleteSpace E] (a : Bands U h) (b : Bands U k) (c : Bands U l)
    (op : IsOpen U) (conn : IsConnected U)
    (strict : ∀ (n : ℕ) u, u ∈ U → (n:ℝ)+1 < a.r n u * h u)
    (cover : ∀ n u, u ∈ U → (∃ j, a.r n u = b.r j u) ∨ ∃ j, a.r n u = c.r j u) :
    (∃ s : ℝ, 1 ≤ s ∧ ∀ u ∈ U, k u = s * h u) ∨
    (∃ t : ℝ, 1 ≤ t ∧ ∀ u ∈ U, l u = t * h u) ∨
    (∃ s t : ℝ, ∀ u ∈ U, k u = s * h u ∧ l u = t * h u) := by
  have pick := a.match_branch b c op conn cover
  by_cases left : ∃ᶠ n in atTop, ∃ j, EqOn (a.r n) (b.r j) U
  · by_cases right : ∃ᶠ n in atTop, ∃ j, EqOn (a.r n) (c.r j) U
    · obtain ⟨s,_,hk⟩ := a.proportional b left conn.nonempty
      obtain ⟨t,_,hl⟩ := a.proportional c right conn.nonempty
      exact Or.inr (Or.inr ⟨s,t,fun u hu => ⟨hk u hu,hl u hu⟩⟩)
    exact Or.inl (a.tail_scale b strict ((not_frequently.mp right).mono
      fun n hn => (pick n).resolve_right hn) conn.nonempty)
  exact Or.inr (Or.inl (a.tail_scale c strict ((not_frequently.mp left).mono
    fun n hn => (pick n).resolve_left hn) conn.nonempty))

end Matheron.Spectrum.Bands
