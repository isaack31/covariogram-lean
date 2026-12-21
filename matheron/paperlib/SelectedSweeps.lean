import ThickRigidity
import SixObstruction
import FactorExchange
import CentralFibres

/-! The two orders of the selected summands. Reflection of the partner
exchanges factors and changes the normalization by a positive constant. -/
open Set Filter Polynomial Module Matheron.Liu
open scoped Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
variable {K L : Set E} {f g : V → ℂ} {a b : C(E,ℝ)} {k : ℕ → ℕ}

theorem rescale_expansion {p : E} {H : Set V} {c : ℂ}
    (expan : UniformExpansion (recentered f p) H)
    (an : AnalyticOnNhd ℂ (fun z => f z * c) univ) :
    UniformExpansion (recentered (fun z => f z * c) p) H := by
  obtain ⟨d,h⟩ := expan
  apply uniform_line_expansion (analytic_recentered an p)
  refine .of_forall fun v _ => ⟨d,fun i hi => ?_⟩
  obtain ⟨R,deg,eq⟩ := (show Along (recentered f p) i d from h i hi).polynomial v
  refine ⟨C c * R,(natDegree_C_mul_le _ _).trans deg,fun t => ?_⟩
  rw [eval_C_mul,← eq,recentered,recentered]
  ring

private theorem rescale_growth (ax : AxisGrowth f k a) (c : ℝ) :
    AxisGrowth (fun z => f z * (Real.exp c:ℂ)) k a := by
  obtain ⟨A,e,h⟩ := ax
  let B : C(E,ℝ) := ⟨fun x => A x + c,by fun_prop⟩
  refine ⟨B,fun x => ?_,fun u => ?_,h.scale⟩
  · change f (axis x) * (Real.exp c:ℂ) = ↑(Real.exp (A x + c))
    rw [e,Real.exp_add,Complex.ofReal_mul]
  · refine (h.conv u).congr fun n => ?_
    rw [Scales.rate_apply,Scales.rate_apply]
    apply Scales.congr
    intro t _
    change (A (t • u) - A 0) / t = (A (t • u) + c - (A 0 + c)) / t
    rw [add_sub_add_right_eq_sub]

theorem all_lines_of_expansions (hK : Body K) (hL : Body L)
    (rem : RemainingOverlap K L (summand a) (summand b)) (sel : Surface.SelectedRates hK hL a b)
    (fact : Factorization K L f g) (hk : StrictMono k) (af : AxisGrowth f k a) (ag : AxisGrowth g k b)
    {p q : E} (ef : UniformExpansion (recentered f p) (horizontal a))
    (eg : UniformExpansion (recentered g q) (horizontal b)) :
    LinesAtContacts K (summand a) (summand b) ∧ LinesAtContacts K (summand b) (summand a) := by
  obtain ⟨split,da,db,dim,_⟩ := rem.prior.plane
  have ab := split.sum
  have ba := ab.trans (add_comm _ _)
  constructor
  · have swapped := fact.exchange hL
    obtain ⟨A,ax,_⟩ := ag
    have unit : g 0 = (Real.exp (A 0):ℂ) := by simpa using ax 0
    have growth : AxisGrowth (fun z => f z * g 0) k a := by
      rw [unit]
      exact rescale_growth af _
    exact lines_at_contacts hK (reflected_body hL) swapped hk growth
      (summand_attains hK ab (fun u => (sel.rates.sum u).trans (add_comm _ _))) ab
      split.left.1 split.left.2.1 db dim
      (rescale_expansion eg swapped.analyticA) (rescale_expansion ef swapped.analyticB)
  · exact lines_at_contacts hK hL fact hk ag (summand_attains hK ba sel.rates.sum) ba
      split.right.1 split.right.2.1 da (by rw [commonPlane,inf_comm]; exact dim) ef eg

theorem contact_lines_of_expansions (hK : Body K) (hL : Body L)
    (rem : RemainingOverlap K L (summand a) (summand b)) (sel : Surface.SelectedRates hK hL a b)
    (fact : Factorization K L f g) (hk : StrictMono k) (af : AxisGrowth f k a) (ag : AxisGrowth g k b)
    {p q : E} (ef : UniformExpansion (recentered f p) (horizontal a))
    (eg : UniformExpansion (recentered g q) (horizontal b)) :
    ContactLines hK (summand a) (summand b) ∧ ContactLines hK (summand b) (summand a) := by
  obtain ⟨ab,ba⟩ := all_lines_of_expansions hK hL rem sel fact hk af ag ef eg
  have sum := rem.prior.plane.1.sum
  exact ⟨ab.generic hK sum,ba.generic hK (sum.trans (add_comm _ _))⟩

theorem selected_contact_lines (hK : Body K) (hL : Body L)
    (rem : RemainingOverlap K L (summand a) (summand b)) (sel : Surface.SelectedRates hK hL a b)
    (fact : Factorization K L f g) (hk : StrictMono k) (af : AxisGrowth f k a) (ag : AxisGrowth g k b)
    (ef : ExpandedAtAllCenters f a (summand b)) (eg : ExpandedAtAllCenters g b (summand a)) :
    ContactLines hK (summand a) (summand b) ∧ ContactLines hK (summand b) (summand a) := by
  obtain ⟨x,hx⟩ := hK.full.mono interior_subset
  rw [rem.prior.plane.1.sum] at hx
  obtain ⟨p,hp,q,hq,_⟩ := hx
  exact contact_lines_of_expansions hK hL rem sel fact hk af ag (ef p hp).1 (eg q hq).1

theorem selected_sweeps (hK : Body K) (hL : Body L)
    (rem : RemainingOverlap K L (summand a) (summand b)) (sel : Surface.SelectedRates hK hL a b)
    (fact : Factorization K L f g) (hk : StrictMono k) (af : AxisGrowth f k a) (ag : AxisGrowth g k b)
    (ef : ExpandedAtAllCenters f a (summand b)) (eg : ExpandedAtAllCenters g b (summand a)) :
    NoTransverse hK (summand a) (summand b) ∧ NoTransverse hK (summand b) (summand a) := by
  obtain ⟨split,da,db,dim,_⟩ := rem.prior.plane
  obtain ⟨left,right⟩ := selected_contact_lines hK hL rem sel fact hk af ag ef eg
  exact ⟨left.noTransverse split.sum split.left.1 split.left.2.1 db dim,
    right.noTransverse (split.sum.trans (add_comm _ _)) split.right.1 split.right.2.1 da
      (by rw [commonPlane,inf_comm]; exact dim)⟩

local notation "X₂" => EuclideanSpace ℝ (Fin 2)
local notation "X₄" => EuclideanSpace ℝ (Fin 4)

/-- The frame is arbitrary. Genericity refers to the slope chart in
that frame, with both orientations of every retained slope. -/
def CentralSections (P Q : Set E) : Prop :=
  ∀ e : E ≃L[ℝ] (X₂ × X₄), (∀ z, (e z).1 = 0 ↔ z ∈ directions P) →
    GenericCentres (e '' Q)

/-- Each expansion controls the opposite summand independently. -/
theorem selected_centres (hK : Body K) (hL : Body L)
    (rem : RemainingOverlap K L (summand a) (summand b)) (fact : Factorization K L f g) :
    (ExpandedAtAllCenters f a (summand b) → CentralSections (summand a) (summand b)) ∧
    (ExpandedAtAllCenters g b (summand a) → CentralSections (summand b) (summand a)) := by
  obtain ⟨split,da,db,dim,_⟩ := rem.prior.plane
  obtain ⟨x,hx⟩ := hK.full.mono interior_subset
  rw [split.sum] at hx
  obtain ⟨p,hp,q,hq,_⟩ := hx
  constructor
  · intro ef e ker
    have swapped := fact.exchange hL
    have diff : -L = summand b + -summand a := by
      rw [split.diff,sub_eq_add_neg,neg_add,neg_neg,add_comm]
    exact generic_centres hK (reflected_body hL) swapped (split.sum.trans (add_comm _ _)) diff
      split.left.1 split.left.2.1 split.left.2.2 split.right.1 split.right.2.1 da db dim ker hp
      (.of_forall fun _ _ _ =>
        section_polynomial_of_expansion ker (rescale_expansion (ef p hp).1 swapped.analyticB) _)
      rem.prior.left
  · intro eg e ker
    have diff : L = summand a + -summand b := by rw [split.diff,sub_eq_add_neg]
    exact generic_centres hK hL fact split.sum diff split.right.1 split.right.2.1 split.right.2.2
      split.left.1 split.left.2.1 db da (by rw [inf_comm]; exact dim) ker hq
      (.of_forall fun _ _ _ => section_polynomial_of_expansion ker (eg q hq).1 _)
      rem.prior.left

/-- The two centres used in the expansions need not belong to their
respective summands. -/
theorem centres_of_expansions (hK : Body K) (hL : Body L)
    (rem : RemainingOverlap K L (summand a) (summand b)) (sel : Surface.SelectedRates hK hL a b)
    (fact : Factorization K L f g) (hk : StrictMono k) (af : AxisGrowth f k a) (ag : AxisGrowth g k b)
    {p q : E} (ef : UniformExpansion (recentered f p) (horizontal a))
    (eg : UniformExpansion (recentered g q) (horizontal b)) :
    CentralSections (summand a) (summand b) ∧ CentralSections (summand b) (summand a) := by
  obtain ⟨split,da,db,_,_⟩ := rem.prior.plane
  obtain ⟨sf,sg⟩ := fact.shift_bounds hK hL
  obtain ⟨ca,cb⟩ := selected_centres hK hL rem fact
  have ac : CenteredGrowth f k a := fun x hx => ⟨af.recenter x,fun _ hu => sub_eq_zero.mpr
    (rate_on_orthogonal hK (split.sum.trans (add_comm _ _))
      (fun v => (sel.rates.sum v).trans (add_comm _ _)) hx hu)⟩
  have bc : CenteredGrowth g k b := fun y hy => ⟨ag.recenter y,fun _ hu =>
    sub_eq_zero.mpr (rate_on_orthogonal hK split.sum sel.rates.sum hy hu)⟩
  exact ⟨ca (all_centres_of_expansion hK (split.sum.trans (add_comm _ _)) split.left.1
    split.left.2.1 fact.typeA fact.analyticA fact.hermitianA sf hk ac
    ⟨g,fact.analyticB,fact.left⟩ da ef),
    cb (all_centres_of_expansion hK split.sum split.right.1 split.right.2.1 fact.typeB
      fact.analyticB fact.hermitianB sg hk bc
      ⟨f,fact.analyticA,fun v => (fact.left v).trans (mul_comm _ _)⟩ db eg)⟩

end Matheron.Boundary
