import MomentSeries
import Mathlib.Tactic.FieldSimp

/-! A rank-one product at the first discrepancy would impose a quadratic
relation on the first two normalized moments of one family. -/
noncomputable section
namespace Matheron.Moments

/-- Independence on an arbitrary reflection-invariant set of tests. -/
def Rigid {X : Type} (σ : X → X) (R U : X → ℂ) : Prop :=
  ∀ c p q h : ℂ, (∀ x, c * U x = p * R x * R (σ x) + q * R x + h) →
    c = 0 ∧ p = 0 ∧ q = 0 ∧ h = 0

def Fixed {X : Type} (A : X → ℂ) := ∃ k, ∀ x, A x = k

variable {X Y : Type} [Nonempty X] [Nonempty Y] {σ : X → X} {τ : Y → Y}
  {R U A : X → ℂ} {S V B : Y → ℂ} {a b c d k m : ℂ}

private theorem fixed_right (x : Rigid σ R U) (y : Rigid τ S V)
    (hd : d ≠ 0) (ha : a = 0 → ∀ t, A t ≠ 0) (hb : b = 0 → ∀ t, B t ≠ 0)
    (h : ∀ t s, (A t + a*S s)*(B s + b*R t) = k*(c*U t + m*R t*S s + d*V s))
    (w : Fixed B) : False := by
  obtain ⟨l,hl⟩ := w
  have e (t : X) := y (k*d) 0 (a*(l+b*R t)-k*m*R t) (A t*(l+b*R t)-k*c*U t) (by
    intro s
    have q := h t s
    rw [hl s] at q
    linear_combination -q)
  obtain ⟨t⟩ := ‹Nonempty X›
  have hk := (mul_eq_zero.mp (e t).1).resolve_right hd
  subst k
  have z (u : X) : l + b*R u = 0 := by
    obtain ⟨_,_,p,q⟩ := e u
    simp only [zero_mul,sub_zero] at p q
    rcases mul_eq_zero.mp p with r|r
    · exact (mul_eq_zero.mp q).resolve_left (ha r u)
    · exact r
  obtain ⟨_,_,hb',hl'⟩ := x 0 0 b l (by intro u; simpa [add_comm] using (z u).symm)
  obtain ⟨s⟩ := ‹Nonempty Y›
  exact hb hb' s ((hl s).trans hl')

theorem obstruction (x : Rigid σ R U) (y : Rigid τ S V)
    (hc : c ≠ 0) (hd : d ≠ 0) (ha : a = 0 → ∀ t, A t ≠ 0)
    (hb : b = 0 → ∀ t, B t ≠ 0) (fb : b = 0 → Fixed B)
    (ea : ∀ t, A (σ t) = A t)
    (h : ∀ t s, (A t + a*S s)*(B s + b*R t) = k*(c*U t + m*R t*S s + d*V s)) :
    False := by
  have nf := fun w => fixed_right x y hd ha hb h w
  have nb : b ≠ 0 := fun p => nf (fb p)
  obtain ⟨v⟩ := ‹Nonempty Y›
  obtain ⟨u,hu⟩ : ∃ u, B u ≠ B v := by
    by_contra! p
    exact nf ⟨B v,p⟩
  let α := (k*m-a*b)*(S u-S v)/(B u-B v)
  let β := (k*d*(V u-V v)-a*(S u*B u-S v*B v))/(B u-B v)
  have f (t : X) : A t = α*R t + β := by
    dsimp [α,β]
    have ne := sub_ne_zero.mpr hu
    field_simp
    linear_combination h t u - h t v
  have g (t : X) : A t = α*R (σ t) + β := (ea t).symm.trans (f (σ t))
  have p := x (k*c) (α*b) (α*B u+β*b+a*b*S u-k*m*S u)
    (β*B u+a*S u*B u-k*d*V u) (by
      intro t
      linear_combination -h t u + B u * f t + (b*R t) * g t)
  have e := (mul_eq_zero.mp p.2.1).resolve_right nb
  exact fixed_right y x hc hb ha (a := b) (b := a) (k := k) (c := d) (m := m)
    (fun s t => by linear_combination h t s) ⟨β,fun t => by rw [f,e,zero_mul,zero_add]⟩

end Matheron.Moments
