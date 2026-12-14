import MomentRigidity

noncomputable section
namespace Matheron.Moments

/-- Only the pure coefficients and their immediate neighbours are required. -/
def Edges (k : Kernel) : Prop :=
  EvenKernel k ∧ ∀ n : ℕ, 0 < n → n % 2 = 0 →
    k n 0 ≠ 0 ∧ k 0 n ≠ 0 ∧ k (n-1) 1 ≠ 0 ∧ k 1 (n-1) ≠ 0

/-- Tests restricted to the open set where the first unequal moment differs. -/
structure First {X : Type} (σ : X → X) (r : X → Seq) (i : ℕ) : Prop where
  inv : Function.Involutive σ
  base : ∀ x, r x 0 = 1
  low : ∀ x, Starts (r x - r (σ x)) i
  ne : ∀ x, (r x - r (σ x)) i ≠ 0
  rigid : Rigid σ (fun x => r x 1) (fun x => r x 2)

variable {X Y : Type} [Nonempty X] [Nonempty Y] {σ : X → X} {τ : Y → Y}
  {r : X → Seq} {s : Y → Seq} {i j : ℕ} {k : Kernel}

def ratio (σ : X → X) (r : X → Seq) (i : ℕ) (u : ℕ → ℂ) (t : X) :=
  u (deg i) * (r t - r (σ t)) (deg i) / (r t - r (σ t)) i

private theorem edge_ratio (x : First σ r i) (u : ℕ → ℂ) {a : ℂ}
    (l : ∀ n : ℕ, 0 < n → n%2 = 0 → u n ≠ 0)
    (m : i%2 = 1 → a ≠ 0) (z : a = 0) :
    Fixed (ratio σ r i u) ∧ ∀ t, ratio σ r i u t ≠ 0 := by
  obtain ⟨t⟩ := ‹Nonempty X›
  have pos : 0 < i := Nat.pos_of_ne_zero (by
    rintro rfl
    exact x.ne t (by simp [x.base]))
  have hi : i%2 = 0 := by
    have := mt m (not_not.mpr z)
    omega
  have h (t : X) : ratio σ r i u t = u i := by
    simp only [ratio,deg,hi,add_zero]
    exact mul_div_cancel_right₀ _ (x.ne t)
  exact ⟨⟨_,h⟩,fun t => (h t).symm ▸ l i pos hi⟩

theorem no_balance (e : Edges k) (x : First σ r i) (y : First τ s j)
    (bal : ∀ t v, Balance k (r t) (s v) (r (σ t)) (s (τ v))) : False := by
  have u := edge_ratio x (fun n => k n 0) (a := k i 1)
    (fun n hn he => (e.2 n hn he).1) (fun hi => by
      simpa using (e.2 (i+1) (by omega) (by omega)).2.2.1)
  have w := edge_ratio y (k 0) (a := k 1 j)
    (fun n hn he => (e.2 n hn he).2.1) (fun hj => by
      simpa using (e.2 (j+1) (by omega) (by omega)).2.2.2)
  refine obstruction x.rigid y.rigid (e.2 2 (by decide) rfl).1
    (e.2 2 (by decide) rfl).2.1 (fun h => (u h).2) (fun h => (w h).2)
    (fun h => (w h).1) ?_ (m := k 1 1)
    (k := if deg i+deg j = 2+(i+j) then k i j else 0) ?_
  · intro t
    simp only [ratio,x.inv t,Pi.sub_apply]
    rw [← neg_sub (r t (deg i)), ← neg_sub (r t i),mul_neg,neg_div_neg_eq]
  · intro t v
    have l := leading (bal t v) e.1 (x.base t) (y.base v) (x.low t) (y.low v)
    have h₁ := x.ne t
    have h₂ := y.ne v
    dsimp only [ratio]
    field_simp
    linear_combination l

end Matheron.Moments
