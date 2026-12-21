import JoinTurns

/-! A zero-free half-ray from turns at consecutive levels.
No enumeration of the normal zeros or simplicity hypothesis is needed. -/
open Set Filter Metric Complex
open scoped Topology Real
noncomputable section
namespace Matheron.DoubleTilt.Turn

variable {A B : ℕ → ℂ → ℂ → ℂ} {a b : ℂ → ℂ} {r : ℝ} {N : ℕ}

def Axis (A : ℕ → ℂ → ℂ → ℂ) (a : ℂ → ℂ) (n : ℕ) : Prop :=
  ∀ z, A n 0 z = 0 ↔ a (n*(π:ℂ)+z) = 0

def Tail (a : ℂ → ℂ) : Prop := ∃ T : ℝ, ∀ t : ℝ, T ≤ t → a t ≠ 0

def Gap (F : ℂ → ℂ → ℂ) (r : ℝ) : Prop :=
  ∀ t ∈ Icc r (π-r), F 0 t ≠ 0

/-- Uniform convergence controls the real intervals between disks. -/
theorem gaps (lim : SineLimit A B) (hr : 0 < r) (small : r < π/2) :
    ∀ᶠ n in atTop, Gap (A n) r ∧ Gap (B n) r := by
  let I := Icc r (π-r)
  let f := fun t : ℝ => ((0:ℂ),(t:ℂ))
  have compact : IsCompact I := isCompact_Icc
  have limits := tendstoLocallyUniformly_iff_forall_isCompact.mp
    (TendstoLocallyUniformly.comp lim f (by unfold f; fun_prop)) I compact
  obtain ⟨x,hx,low⟩ := compact.exists_isMinOn (nonempty_Icc.mpr (by linarith))
    Real.continuous_sin.continuousOn
  have pos := Real.sin_pos_of_pos_of_lt_pi (hr.trans_le hx.1) (hx.2.trans_lt (sub_lt_self _ hr))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp limits _ pos] with n hn
  have free (t : ℝ) (ht : t ∈ I) : A n 0 t * B n 0 t ≠ 0 := by
    intro hit
    have test := hn t ht
    change dist (sinc 0 * sin (t:ℂ)) (A n 0 t * B n 0 t) < Real.sin x at test
    rw [hit,dist_zero_right,sinc_zero,one_mul,← ofReal_sin,norm_real,Real.norm_eq_abs] at test
    exact test.not_ge ((low ht).trans (le_abs_self _))
  exact ⟨fun t ht e => free t ht (mul_eq_zero_of_left e _),
    fun t ht e => free t ht (mul_eq_zero_of_right _ e)⟩

private theorem next (h : Axis A a N) (k : Axis A a (N+1))
    (endpt : Clear (A N) 0 π r) : Clear (A (N+1)) 0 0 r := by
  intro z hz hit
  apply endpt ((π:ℂ)+z) (by simpa [mem_closedBall,dist_eq_norm] using hz)
  apply (h _).mpr
  rw [show N*(π:ℂ)+(π+z) = ((↑(N+1:ℕ)):ℂ)*π+z by push_cast; ring]
  exact (k z).mp hit

theorem propagate (hr : 0 < r)
    (all : ∀ n ≥ N, Axis A a n ∧ Gap (A n) r ∧
      (Clear (A n) 0 0 r → Clear (A n) 0 π r))
    (seed : Clear (A N) 0 0 r) : Tail a := by
  have disks (n : ℕ) (hn : N ≤ n) : Clear (A n) 0 0 r := by
    induction n, hn using Nat.le_induction with
    | base => exact seed
    | succ i hi ih =>
      exact next (all i hi).1 (all _ (by omega)).1 ((all i hi).2.2 ih)
  refine ⟨N*π,fun t ht => ?_⟩
  let n := ⌊t/π⌋₊
  have p := Real.pi_pos
  have hn : N ≤ n := Nat.le_floor ((le_div_iff₀ p).mpr ht)
  let u := t-n*π
  have hu : 0 ≤ u := sub_nonneg.mpr ((le_div_iff₀ p).mp
    (Nat.floor_le (show 0 ≤ t/π from (Nat.cast_nonneg N).trans ((le_div_iff₀ p).mpr ht))))
  have up : u ≤ π := by
    have hi : t < (n+1)*π := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one _)
    unfold u
    linarith
  obtain ⟨axis,gap,move⟩ := all n hn
  have left := disks n hn
  have good : A n 0 u ≠ 0 := by
    by_cases low : u ≤ r
    · exact left u (by simpa [mem_closedBall,abs_of_nonneg hu] using low)
    by_cases high : π-r ≤ u
    · apply move left
      rw [mem_closedBall,dist_eq_norm,← ofReal_sub,norm_real,Real.norm_eq_abs,abs_le]
      constructor <;> linarith
    exact gap u ⟨(not_le.mp low).le,(not_le.mp high).le⟩
  intro hit
  apply good
  apply (axis _).mpr
  rwa [show n*(π:ℂ)+(u:ℂ) = t by unfold u; push_cast; ring]

/-- At each high level it suffices to find one column, chosen afresh
among the first three, with two nonsingular crossing neighborhoods. -/
def Columns (A B : ℕ → ℂ → ℂ → ℂ) : Prop :=
  ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop, ∃ p ∈ Icc (1:ℕ) 3,
    Separate (A n) (B n) (p*π) 0 (4*r) ∧ Separate (A n) (B n) (p*π) π (4*r)

theorem tail (lim : SineLimit A B) (cols : Columns A B)
    (da : ∀ n, Differentiable ℂ (Function.uncurry (A n)))
    (db : ∀ n, Differentiable ℂ (Function.uncurry (B n)))
    (agree : ∀ᶠ n in atTop, ConjugateZeros (A n) (B n) ∧ Axis A a n ∧ Axis B b n) :
    Tail a ∨ Tail b := by
  have turns : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ p ∈ Icc (1:ℕ) 3, ∀ᶠ n in atTop,
      ConjugateZeros (A n) (B n) → Separate (A n) (B n) (p*π) 0 (4*r) →
      Separate (A n) (B n) (p*π) π (4*r) → Joined (A n) (B n) π r := by
    apply (finite_Icc _ _).eventually_all.mpr
    intro p hp
    have pos : 0 < p := hp.1
    exact join_turns lim (ofReal_ne_zero.mpr (mul_pos (Nat.cast_pos.mpr pos) Real.pi_pos).ne')
      (by push_cast; exact sin_nat_mul_pi p)
      sin_pi da db
  have small : ∀ᶠ r : ℝ in 𝓝[>] 0, r < π/2 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity))
  obtain ⟨r,⟨⟨⟨hr,lt⟩,rim⟩,avail⟩,useTurn⟩ :=
    ((((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and small).and
      (isolated_sine 0)).and cols).and turns |>.exists
  have dz : sinc 0 ≠ 0 := sinc_zero.trans_ne one_ne_zero
  have an : Differentiable ℂ sinc := fun z =>
    ((differentiable_sin.analyticAt z).dslope 0).differentiableAt
  have hits := transfer (fun n => (da n).continuous) (fun n => (db n).continuous)
    (fun n => vertical_slice (da n)) (fun n => vertical_slice (db n)) lim an
    differentiable_sin.continuous dz dz sin_zero hr rim
  have both : ∀ᶠ n in atTop, Axis A a n ∧ Axis B b n ∧ Gap (A n) r ∧ Gap (B n) r ∧
      Joined (A n) (B n) π r ∧ ¬ (Clear (A n) 0 0 r ∧ Clear (B n) 0 0 r) := by
    filter_upwards [agree,gaps lim hr lt,avail,(finite_Icc _ _).eventually_all.mpr useTurn,hits]
      with n data gap two step hit
    obtain ⟨p,hp,left,right⟩ := two
    exact ⟨data.2.1,data.2.2,gap.1,gap.2,step p hp data.1 left right,hit.2.2⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 both
  rcases (hN N le_rfl).2.2.2.2.1 with h|h
  · left
    refine propagate hr (N := N) (A := A) ?_ h.1
    intro n hn
    obtain ⟨a₁,_,g,_,j,non⟩ := hN n hn
    exact ⟨a₁,g,fun x => (j.resolve_right fun y => non ⟨x,y.1⟩).2⟩
  right
  refine propagate hr (N := N) (A := B) ?_ h.1
  intro n hn
  obtain ⟨_,b₁,_,g,j,non⟩ := hN n hn
  exact ⟨b₁,g,fun y => (j.resolve_left fun x => non ⟨x.1,y⟩).2⟩

end Matheron.DoubleTilt.Turn
