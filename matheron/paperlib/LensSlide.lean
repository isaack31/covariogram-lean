import LensContacts

open Set Filter MeasureTheory
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

variable {D S : Set Base} {r : Base → ℝ}


/-- On an overlap unchanged by sliding one copy, equality of the
first moments forces equality in the concavity inequality pointwise. -/
theorem MomentEven.slide (h : MomentEven D r 1) (k : IsCompact D) (b : ConcaveOn ℝ D r)
    (c : ContinuousOn r D) {u v w : Base} {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (sum : a+d = 1) (mid : v = a • u + d • w)
    (hu : lens D u = S) (hv : lens D v = S) (hw : lens D w = S)
    (full : (interior S).Nonempty) {x : Base} (hx : x ∈ S) :
    r (x-v) = a*r (x-u) + d*r (x-w) := by
  have l : IsCompact S := hu ▸ lens_compact k u
  have z : Convex ℝ S := hu ▸ lens_convex b.1 u
  let G (t y : Base) := r (y-t)
  have cg {t} (e : lens D t = S) : ContinuousOn (G t) S := by rw [← e];exact on_sub c
  have ig {t} (e : lens D t = S) : IntegrableOn (G t) S := (cg e).integrableOn_compact l
  have mass {t} (e : lens D t = S) : (∫ y in S, G t y) = ∫ y in S, r y := by
    rw [← e]
    simpa only [G,lens,pow_one] using (h.intersection k b.1 c t).symm
  let f y := G v y - (a*G u y + d*G w y)
  have cf : ContinuousOn f S :=
    (cg hv).sub ((continuousOn_const.mul (cg hu)).add (continuousOn_const.mul (cg hw)))
  have pos (y) (hy : y ∈ S) : 0 ≤ f y := by
    have mem {t} (e : lens D t = S) : y-t ∈ D := (show y ∈ lens D t by rwa [e]).2
    have q := b.2 (mem hu) (mem hw) ha hd sum
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,sum,one_smul,← mid,
      smul_eq_mul,smul_eq_mul] at q
    exact sub_nonneg.mpr q
  have zero : ∫ y in S, f y = 0 := by
    have add : IntegrableOn (fun y => a*G u y + d*G w y) S :=
      ((ig hu).const_mul a).add ((ig hw).const_mul d)
    unfold f
    rw [integral_sub (ig hv) add,integral_add ((ig hu).const_mul a) ((ig hw).const_mul d),
      integral_const_mul,integral_const_mul,mass hu,mass hw,mass hv,← add_mul,sum,one_mul,sub_self]
  exact sub_eq_zero.mp (eq_of_nonneg_integral l z full cf pos zero hx)

end Matheron.Fibre.Modes.Horizontal
