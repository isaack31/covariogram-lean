import Prism

open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Fibre.Modes

/-- Three Laplace coefficients in the order upper, middle, lower.
Pairings are complex bilinear throughout. -/
abbrev Triple := ℂ × ℂ × ℂ

def pair (x y : Triple) : ℂ := x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2

def minors (x y : Triple) : Triple :=
  (x.2.1*y.2.2 - x.2.2*y.2.1, x.2.2*y.1 - x.1*y.2.2, x.1*y.2.1 - x.2.1*y.1)

private theorem lagrange (x y u v : Triple) :
    pair (minors x y) (minors u v) = pair x u * pair y v - pair x v * pair y u := by
  simp only [minors,pair]
  ring

private theorem perp (x y : Triple) : pair (minors x y) x = 0 := by
  simp only [minors,pair]
  ring

private theorem triple (x y z : Triple) :
    minors (minors x y) z = pair x z • y - pair y z • x := by
  ext <;> simp [minors,pair] <;> ring

private theorem nonzero (p q a : Triple) (hp : pair p a ≠ 0) (hq : q ≠ 0)
    (per : pair q a = 0) : minors p q ≠ 0 := by
  intro e
  have t := triple p q a
  rw [e,per,zero_smul,sub_zero] at t
  have e0 : minors 0 a = 0 := by ext <;> simp [minors]
  rw [e0] at t
  exact smul_ne_zero hp hq t.symm

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [PreconnectedSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [PreconnectedSpace F]

/-- Every nonzero linear combination is entire and nontrivial. -/
def Full (U : E → Triple) : Prop :=
  ∀ p : Triple, p ≠ 0 → AnalyticOnNhd ℂ (fun x => pair p (U x)) univ ∧
    ∃ x, pair p (U x) ≠ 0

private theorem avoid {U : E → Triple} (h : Full U) {p : Triple} (hp : p ≠ 0)
    {w : E → Triple} (cw : Continuous w) {a : E} (ha : w a ≠ 0) :
    ∃ x, pair p (U x) ≠ 0 ∧ w x ≠ 0 := by
  obtain ⟨an,b,hb⟩ := h p hp
  by_contra! contra
  have vanish : (fun x => pair p (U x)) =ᶠ[𝓝 a] fun _ => 0 := by
    filter_upwards [cw.continuousAt.eventually_ne ha] with x hx
    exact Classical.byContradiction (fun he => hx (contra x he))
  exact hb (congrFun (an.eq_of_eventuallyEq analyticOnNhd_const vanish) b)

/-- Two nonzero families of alternating minors cannot be orthogonal.
The proof uses no positivity or Hermitian conjugation. -/
theorem rank_three {U U' : E → Triple} {V V' : F → Triple}
    (hu : Full U) (hv : Full V)
    (cu : Continuous fun x => minors (U x) (U' x))
    (cv : Continuous fun y => minors (V y) (V' y))
    (h : ∀ x y, pair (U x) (V y) * pair (U' x) (V' y) =
      pair (U x) (V' y) * pair (U' x) (V y)) :
    (∀ x, minors (U x) (U' x) = 0) ∨ ∀ y, minors (V y) (V' y) = 0 := by
  let P (x) := minors (U x) (U' x)
  let Q (y) := minors (V y) (V' y)
  have orth (x y) : pair (P x) (Q y) = 0 := by
    unfold P Q
    rw [lagrange,h,sub_self]
  by_contra! bad
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := bad
  obtain ⟨x,hx,px⟩ := avoid hu ha cu ha
  have nn := nonzero (P a) (P x) (U x) hx px (perp _ _)
  obtain ⟨y,hy,qy⟩ := avoid hv nn cv hb
  apply nonzero _ _ _ hy qy (perp _ _)
  rw [triple,orth,orth,zero_smul,zero_smul,sub_self]


local notation "Plane" => ℝ × ℝ
local notation "Form" => Plane →L[ℝ] ℂ

/-- Scalar normalizations of the extreme coefficients are allowed.
The same upper and lower multipliers must work on reflection, which
interchanges the two extreme labels. -/
def Roofs (A : Set (Plane × ℝ)) (t : ℂ) (U U' : Form → Triple) : Prop :=
  ∃ a b : ℂ, ∀ f,
    t * Z A f t = a * (U f).1 - b * (U f).2.2 ∧
    t * Z A (-f) (-t) = a * (U' f).1 - b * (U' f).2.2 ∧
    t * Z (grow A) f t = Complex.exp t * a * (U f).1 - Complex.exp (-t) * b * (U f).2.2 ∧
    t * Z (grow A) (-f) (-t) =
      Complex.exp t * a * (U' f).1 - Complex.exp (-t) * b * (U' f).2.2

theorem Roofs.det_zero {A : Set (Plane × ℝ)} {t : ℂ} {U U' : Form → Triple}
    (r : Roofs A t U U') (ht : t ≠ 0) (f : Form)
    (van : (minors (U f) (U' f)).2.1 = 0) : det A f t = 0 := by
  obtain ⟨a,b,h⟩ := r
  obtain ⟨p,q,u,v⟩ := h f
  suffices e : t^2 * det A f t = 0 from (mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 ht)
  calc
    _ = (t * Z (grow A) f t) * (t * Z A (-f) (-t)) -
        (t * Z A f t) * (t * Z (grow A) (-f) (-t)) := by unfold det; ring
    _ = a*b*(Complex.exp t - Complex.exp (-t)) * (minors (U f) (U' f)).2.1 := by
      rw [p,q,u,v]
      simp only [minors]
      ring
    _ = 0 := by rw [van, mul_zero]

/-- Frequency-wise hypotheses for a three-term expansion of the two
Laplace products. The planar integral producing this expansion is an
external hypothesis. -/
def Expansion (A B : Set (Plane × ℝ)) (t : ℂ) : Prop :=
  ∃ U U' V V' : Form → Triple, Full U ∧ Full V ∧
    Continuous (fun x => minors (U x) (U' x)) ∧ Continuous (fun y => minors (V y) (V' y)) ∧
    Roofs A t U U' ∧ Roofs B t V V' ∧
    ∀ x y, pair (U x) (V y) * pair (U' x) (V' y) =
      pair (U x) (V' y) * pair (U' x) (V y)

/-- An expansion on just one open set of vertical frequencies forces
at least one of the two projected bodies to be a sheared prism. -/
theorem prism_alternative {A B : Set (Plane × ℝ)} (a : Source A) (b : Source B)
    {t : ℂ} (ht : t ≠ 0) (h : ∀ᶠ z in 𝓝 t, Expansion A B z) : Prism A ∨ Prism B := by
  have vanish (f g : Form) : (fun z => det A f z * det B g z) = fun _ => 0 := by
    apply ((entire_det a.compact f).mul (entire_det b.compact g)).eq_of_eventuallyEq
      analyticOnNhd_const (z₀ := t)
    filter_upwards [h,eventually_ne_nhds ht] with z hz nz
    obtain ⟨U,U',V,V',u,v,cu,cv,r,s,m⟩ := hz
    rcases rank_three u v cu cv m with k|k
    · exact mul_eq_zero_of_left (r.det_zero nz f (by rw [k]; rfl)) _
    · exact mul_eq_zero_of_right _ (s.det_zero nz g (by rw [k]; rfl))
  have T := triangle_body
  by_cases u : ∀ f z, det A f z = 0
  · exact Or.inl (prism a (match_of_det a.compact a.convex T.compact T.convex u))
  push Not at u
  obtain ⟨f,z,hf⟩ := u
  refine Or.inr (prism b (match_of_det b.compact b.convex T.compact T.convex ?_))
  intro g w
  have e : det B g =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [((entire_det a.compact f) z trivial).continuousAt.eventually_ne hf] with x hx
    exact (mul_eq_zero.mp (show det A f x * det B g x = 0 from congrFun (vanish f g) x)).resolve_left hx
  exact congrFun ((entire_det b.compact g).eq_of_eventuallyEq analyticOnNhd_const e) w

end Matheron.Fibre.Modes
