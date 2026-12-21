import SixBridge
import MovingSector
import RemainingSix

/-! A single choice of summands serves both the zero tests and the geometric
exclusions. All centers in each summand are allowed simultaneously. -/
noncomputable section
namespace Matheron
open scoped Pointwise RealInnerProductSpace
open Liu
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "Dual₆" => (E₆ →L[ℝ] ℂ)
variable {K L : Set E₆}

def Liu.ExpandedAtAllCenters (f : Dual₆ → ℂ) (a : C(E₆,ℝ)) (Q : Set E₆) : Prop :=
  ∀ p ∈ summand a, UniformExpansion (recentered f p) (horizontal a) ∧
    (CommonSections a Q → SeparatedTop (recentered f p) (horizontal a))

private theorem factor_alternative {a : C(E₆,ℝ)} {Q : Set E₆} {f : Dual₆ → ℂ} {k : ℕ → ℕ}
    (hK : Body K) (sum : K = Q + summand a) (c : IsCompact (summand a))
    (v : Convex ℝ (summand a)) (ht : FiniteType f) (an : AnalyticOnNhd ℂ f Set.univ)
    (herm : ∀ z, f (bar z) = star (f z)) (sb : ShiftBound f) (hk : StrictMono k)
    (hg : CenteredGrowth f k a) (hd : TransformDivisor K f)
    (rank : Module.finrank ℝ (directions (summand a)) = 4) :
    (BandEscape f a ∧ HighRays f a) ∨ ExpandedAtAllCenters f a Q := by
  by_cases bands : LocalBands f a
  case neg =>
    have escape := bandEscape_of_not_localBands bands
    exact .inl ⟨escape,(escape.fixed_rays rank ht an (hd.unit hK)).high hK hd herm⟩
  right
  intro p hp
  have div := hd.recenter p
  have ha := analytic_recentered an p
  have ft := ht.recenter p
  have ang := (bands.recenter p).input ft ha (div.unit hK)
  have ex := uniform_line_expansion ha
    (local_polynomials_of_angular ht an herm sb hk hg hp ang)
  exact ⟨ex,fun h => div.at_contacts hK ha ft ex (h.contacts hK sum c v)⟩

/-- A horizontal expansion at an arbitrary point rules out the
unbounded sequence of zeros, hence gives the expansions based at
all points of the selected summand. -/
theorem Liu.all_centres_of_expansion {a : C(E₆,ℝ)} {Q : Set E₆} {f : Dual₆ → ℂ} {k : ℕ → ℕ}
    (hK : Body K) (sum : K = Q + summand a) (c : IsCompact (summand a))
    (v : Convex ℝ (summand a)) (ht : FiniteType f) (an : AnalyticOnNhd ℂ f Set.univ)
    (herm : ∀ z, f (bar z) = star (f z)) (sb : ShiftBound f) (hk : StrictMono k)
    (hg : CenteredGrowth f k a) (hd : TransformDivisor K f)
    (rank : Module.finrank ℝ (directions (summand a)) = 4) {p : E₆}
    (expan : UniformExpansion (recentered f p) (horizontal a)) :
    ExpandedAtAllCenters f a Q := by
  refine (factor_alternative hK sum c v ht an herm sb hk hg hd rank).resolve_left ?_
  rintro ⟨_,_,u,S,lim,_,count,high⟩
  obtain ⟨t,off⟩ : ∃ t, t ∉ S := by
    by_contra! h
    exact Set.not_countable_univ (α := ℝ) (count.mono fun t _ => h t)
  obtain ⟨n,_,orth,_,rays⟩ := high t off
  have hor : axis n ∈ horizontal a := by
    intro z hz
    change (⟪n,z⟫ : ℂ) = 0
    rw [((directions (summand a)).mem_orthogonal' n).mp orth z hz,Complex.ofReal_zero]
  have cont := (an 0 (Set.mem_univ _)).continuousAt
  obtain ⟨j,hj⟩ := ((cont.tendsto.comp lim).eventually
    (eventually_ne_nhds (hd.unit hK))).exists
  obtain ⟨w,large,zeros⟩ := rays j
  obtain ⟨d,h⟩ := expan
  obtain ⟨P,_,poly⟩ := (show Along (recentered f p) (axis n) d from h _ hor).polynomial (u j)
  have nonzero : P ≠ 0 := by
    intro bad
    have nz : recentered f p (u j) ≠ 0 := mul_ne_zero hj (Complex.exp_ne_zero _)
    apply nz
    have sm : (0 : ℂ) • axis n = 0 := by ext1 z; exact zero_mul _
    simpa [bad,sm] using poly 0
  have roots := Polynomial.finite_setOfPred_isRoot nonzero
  obtain ⟨M,bound⟩ := (roots.image Complex.im).bddAbove
  obtain ⟨i,hi⟩ := (large.eventually (Filter.eventually_gt_atTop M)).exists
  have root : P.IsRoot (w i) := by
    change P.eval (w i) = 0
    rw [← poly,recentered,(zeros i).2,zero_mul]
  exact (not_lt.mpr (bound ⟨w i,root,rfl⟩)) hi

/-- On the very same overlapping summands, a failure of classification forces
each factor either to admit simultaneous expansions at all centres
or to have zeros at positive unbounded frequencies on fixed lines. -/
theorem six_obstruction (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (bad : ¬ Equivalent K L) (failure : ¬ SixProducts K L) :
    ∃ (a b : C(E₆,ℝ)) (f g : Dual₆ → ℂ) (k : ℕ → ℕ),
      RemainingOverlap K L (summand a) (summand b) ∧ Surface.SelectedRates hK hL a b ∧
      Factorization K L f g ∧ StrictMono k ∧ AxisGrowth f k a ∧ AxisGrowth g k b ∧
      CenteredGrowth f k a ∧ CenteredGrowth g k b ∧
      ((BandEscape f a ∧ HighRays f a) ∨ ExpandedAtAllCenters f a (summand b)) ∧
      ((BandEscape g b ∧ HighRays g b) ∨ ExpandedAtAllCenters g b (summand a)) := by
  obtain ⟨a,b,f,g,k,h,r,F,hk,x,y,hx,hy⟩ := selected_six_exception hK hL eq bad failure
  have rem := h.remaining hK hL eq bad (mt productPair_iff_sixProducts.mp failure)
  obtain ⟨sf,sg⟩ := F.shift_bounds hK hL
  exact ⟨a,b,f,g,k,rem,r,F,hk,x,y,hx,hy,
    factor_alternative hK (h.1.sum.trans (add_comm _ _)) h.1.left.1 h.1.left.2.1
      F.typeA F.analyticA F.hermitianA sf hk hx ⟨g,F.analyticB,F.left⟩ h.2.1,
    factor_alternative hK h.1.sum h.1.right.1 h.1.right.2.1 F.typeB F.analyticB F.hermitianB
      sg hk hy ⟨f,F.analyticA,fun v => (F.left v).trans (mul_comm _ _)⟩ h.2.2.1⟩

end Matheron
