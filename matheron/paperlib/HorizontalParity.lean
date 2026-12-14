import SquareTensor

open Set Module MeasureTheory
open scoped Pointwise
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

def powers (r : Base → ℝ) (x : Base) : Triple :=
  ((r x : ℂ)^2,(r x : ℂ)^1,(r x : ℂ)^0)

def swap (t : Triple) : Triple := (t.2.2, t.2.1, t.1)

/-- Denominator-free version of parity for the two normalized moments.
The tests may also be complex, so no division by a vanishing transform occurs. -/
def TwoEven (D : Set Base) (r : Base → ℝ) : Prop :=
  ∀ f : Test, ∀ j ∈ ({1,2} : Set ℕ),
    horizontal D (fun x => (r x : ℂ)^j) f * horizontal D (fun _ => 1) (-f) =
    horizontal D (fun x => (r x : ℂ)^j) (-f) * horizontal D (fun _ => 1) f

variable {D E : Set Base} {r s : Base → ℝ} {a : Triple}

theorem summable (k : IsCompact D) (c : ContinuousOn r D) :
    SummableOn D (powers r) := by
  have t (n : ℕ) : IntegrableOn (fun x => (r x : ℂ)^n) D :=
    (show ContinuousOn (fun x => (r x : ℂ)^n) D by fun_prop).integrableOn_compact k
  exact ⟨t 2,t 1,t 0⟩

private theorem from_minors (z : ∀ f, minors (column D (powers r) f)
    (column D (powers r) (-f)) = 0) : TwoEven D r := by
  intro f j hj
  have t := z f
  simp only [minors,column,powers,pow_zero,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero,
    sub_eq_zero] at t
  simp only [mem_insert_iff,mem_singleton_iff] at hj
  rcases hj with rfl|rfl
  · exact t.1.trans (mul_comm _ _)
  · exact t.2.1.symm.trans (mul_comm _ _)

private theorem full_swap {U : Test → Triple} (h : Full U) :
    Full (fun f => swap (U f)) := by
  intro t ne
  have n : swap t ≠ 0 := fun e => ne (congrArg swap e)
  have e (x : Triple) : pair t (swap x) = pair (swap t) x := by simp only [swap,pair]; ring
  simp_rw [e]
  exact h _ n

private theorem cancel_swap (h : Regular a) {u v : Triple}
    (m : minors (scale a (swap u)) (scale a (swap v)) = 0) : minors u v = 0 := by
  have j : minors (scale a (swap u)) (scale a (swap v)) =
      scale (-(a.2.1*a.2.2),-(a.1*a.2.2),-(a.1*a.2.1)) (swap (minors u v)) := by
    ext <;> simp only [minors,scale,swap] <;> ring
  rw [j] at m
  simp [scale,swap,h.1,h.2.1,h.2.2,Prod.ext_iff] at m
  exact Prod.ext m.2.2 (Prod.ext m.2.1 m.1)

theorem minors_alternative {U V : Test → Triple} (l : Full U) (r : Full V)
    (cu : Continuous U) (cv : Continuous V) (h : Regular a)
    (eq : ∀ f g, pair (U f) (scale a (swap (V g))) * pair (U (-f)) (scale a (swap (V (-g)))) =
      pair (U f) (scale a (swap (V (-g)))) * pair (U (-f)) (scale a (swap (V g)))) :
    (∀ f, minors (U f) (U (-f)) = 0) ∨ ∀ g, minors (V g) (V (-g)) = 0 := by
  have cont {Z : Test → Triple} (cz : Continuous Z) :
      Continuous (fun x => minors (Z x) (Z (-x))) := by unfold minors; fun_prop
  have c : Continuous (fun f => scale a (swap (V f))) := by
    unfold scale swap
    fun_prop
  rcases rank_three l ((full_swap r).scale_by h) (cont cu) (cont c) eq with x|x
  · exact .inl x
  · exact .inr fun g => cancel_swap h (x g)

theorem alternate (k : IsCompact D) (l : IsCompact E) (cr : ContinuousOn r D)
    (cs : ContinuousOn s E) (v : Varies D r) (w : Varies E s) (h : Regular a)
    (eq : ∀ f g, let U := column D (powers r)
                 let V := fun t => scale a (swap (column E (powers s) t))
                 pair (U f) (V g) * pair (U (-f)) (V (-g)) =
                   pair (U f) (V (-g)) * pair (U (-f)) (V g)) :
    TwoEven D r ∨ TwoEven E s := by
  have u := summable k cr
  have t := summable l cs
  have left : Full (column D (powers r)) := full_powers k u
    (fun _ hx => cr.continuousAt (mem_interior_iff_mem_nhds.mp hx)) v
  have right : Full (column E (powers s)) := full_powers l t
    (fun _ hx => cs.continuousAt (mem_interior_iff_mem_nhds.mp hx)) w
  exact (minors_alternative left right (u.continuous k) (t.continuous l) h eq).imp
    from_minors from_minors

end Matheron.Fibre.Modes.Horizontal
