import SingleAxis
import RayTests

/-! Any zero of a common divisor forces the first derivatives of the
two body transforms to be dependent. On one exposed axis it suffices
to control these common zeros, even if the others are infinite. -/
open Set Filter Matheron.Liu
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
variable {f g h : V → ℂ} {K L : Set E} {b : C(E,ℝ)} {u v p : E} {z : V} {k : ℕ → ℕ}

/-- Vanishing of all two by two minors includes singular zeros. -/
def TangentZero (K L : Set E) (z : V) : Prop :=
  exponentialTransform K z = 0 ∧ exponentialTransform L (-z) = 0 ∧
  ∀ x y : V, fderiv ℂ (exponentialTransform K) z x *
      fderiv ℂ (fun w => exponentialTransform L (-w)) z y =
    fderiv ℂ (exponentialTransform K) z y *
      fderiv ℂ (fun w => exponentialTransform L (-w)) z x

private theorem gradient_product (df : DifferentiableAt ℂ f z)
    (dg : DifferentiableAt ℂ g z) (zero : g z = 0) (x : V) :
    fderiv ℂ (fun v => f v * g v) z x = f z * fderiv ℂ g z x := by
  change fderiv ℂ (f * g) z x = _
  rw [fderiv_mul df dg]
  simp [zero]

theorem tangent_zero (fact : Factorization K L f g) (zero : g z = 0) : TangentZero K L z := by
  refine ⟨by rw [fact.left,zero,mul_zero],by rw [fact.right,neg_neg,zero,mul_zero],?_⟩
  have df : Differentiable ℂ f := fun y => (fact.analyticA y (mem_univ _)).differentiableAt
  have dn : Differentiable ℂ (fun y => f (-y)) := df.comp differentiable_id.neg
  have dg := (fact.analyticB z (mem_univ _)).differentiableAt
  have left : exponentialTransform K = fun y => f y * g y := funext fact.left
  have right : (fun y => exponentialTransform L (-y)) = fun y => f (-y) * g y := by
    funext y
    rw [fact.right,neg_neg]
  intro x y
  rw [left,right,gradient_product (df z) dg zero,gradient_product (df z) dg zero,
    gradient_product (dn z) dg zero,gradient_product (dn z) dg zero]
  ring

/-- The aligned cap comparison is needed on just one subsequence. -/
def TestedAxis (K L : Set E) (u : E) : Prop :=
  ∀ w : ℕ → ℂ, Tendsto (fun j => (w j).im) atTop atTop →
    (∀ j, |(w j).re| ≤ 512*(w j).im) →
    (∀ j, TangentZero K L (w j • Liu.axis u)) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ AlignedProfile K L (fun j => w (φ j) • Liu.axis u)

theorem tested_of_finite (fin : Set.Finite {w : ℂ | TangentZero K L (w • Liu.axis u)}) :
    TestedAxis K L u := by
  intro w large _ hit
  obtain ⟨M,bd⟩ := (fin.image Complex.im).bddAbove
  obtain ⟨j,hj⟩ := (large.eventually (eventually_gt_atTop M)).exists
  exact (hj.not_ge (bd ⟨w j,hit j,rfl⟩)).elim

theorem TestedAxis.finite (test : TestedAxis K L u)
    (hK : Body K) (hL : Body L) (fact : Factorization K L f g)
    (div : TransformDivisor K h) (herm : ∀ z, h (bar z) = star (h z))
    (ht : FiniteType h) (an : AnalyticOnNhd ℂ h univ)
    (share : ∀ z, h z = 0 → g z = 0) :
    Set.Finite {w : ℂ | h (w • Liu.axis u) = 0} := by
  by_contra inf
  have nz := div.unit hK
  have ray := ht.shifted_ray an 0 (Liu.axis u) nz
  have many : {w : ℂ | h (0 + w • Liu.axis u) / h 0 = 0}.Infinite := by
    simpa only [zero_add,div_eq_zero_iff,nz,or_false] using
      (show {w : ℂ | h (w • Liu.axis u) = 0}.Infinite from inf)
  have hits (R : ℝ) : ∃ w : ℂ, R < ‖w‖ ∧ h (0 + w • Liu.axis u) = 0 := by
    obtain ⟨w,gt,eq⟩ := far_zero ray many R
    exact ⟨w,gt,(div_eq_zero_iff.mp eq).resolve_right nz⟩
  have real : bar (0:V) = 0 := by ext1 x; simp [bar_apply]
  choose w hw bd zero using fun j : ℕ =>
    large_frequency hK div herm real (fun _ _ => by simp) hits (j:ℝ)
  simp only [zero_add] at zero
  have all (j) := share _ (zero j)
  obtain ⟨φ,_,data⟩ := test w
    (tendsto_atTop_mono (fun j => (hw j).le) tendsto_natCast_atTop_atTop)
    bd (fun j => tangent_zero fact (all j))
  exact data.excludes hK hL fact (fun _ => all _)

/-- Finiteness of the nontransverse intersections is required only on
one real translate. A subsequence test at the origin also suffices. -/
def LineTest (K L : Set E) (u : E) : Prop :=
  (∃ y : E, Set.Finite {z : ℂ | TangentZero K L (Liu.axis y + z • Liu.axis u)}) ∨
    TestedAxis K L u

theorem LineTest.finite (test : LineTest K L u)
    (hK : Body K) (hL : Body L) (fact : Factorization K L f g)
    (div : TransformDivisor K h) (herm : ∀ z, h (bar z) = star (h z))
    (ht : FiniteType h) (an : AnalyticOnNhd ℂ h univ)
    (share : ∀ z, h z = 0 → g z = 0) :
    ∃ y : E, Set.Finite {z : ℂ | h (Liu.axis y + z • Liu.axis u) = 0} := by
  rcases test with ⟨y,fin⟩ | seq
  · exact ⟨y,fin.subset fun _ hz => tangent_zero fact (share _ hz)⟩
  exact ⟨0,by simpa only [map_zero,zero_add] using seq.finite hK hL fact div herm ht an share⟩

theorem LineTest.of_direction (d : FiniteDirection K L u) : LineTest K L u := by
  obtain ⟨x,real,neigh⟩ := d
  let l := Complex.reCLM.comp x
  let y := (InnerProductSpace.toDual ℝ E).symm l
  have eq : x = Liu.axis y := by
    ext1 z
    change x z = (⟪(InnerProductSpace.toDual ℝ E).symm l,z⟫ : ℂ)
    rw [InnerProductSpace.toDual_symm_apply]
    exact (real_form real z).symm
  have fin := neigh.self_of_nhds real
  rw [eq] at fin
  exact .inl ⟨y,fin.subset fun _ hz => ⟨hz.1,hz.2.1⟩⟩

theorem LineTest.of_axis (d : FiniteAxis K L u) : LineTest K L u :=
  .inr (tested_of_finite (d.subset fun _ hz => ⟨hz.1,hz.2.1⟩))

/-- The two centres may be chosen independently. The second test
can be replaced by transverse nondecay at either end of the first axis,
with the choice of end allowed to depend on the frequency. -/
def TangentAxis (K L : Set E) (b : C(E,ℝ)) : Prop :=
  ∃ u ∈ (directions (summand b))ᗮ, ∃ v ∈ (directions (summand b))ᗮ,
    (∀ i ∈ horizontal b, ∃ s t : ℂ, i = s • Liu.axis u + t • Liu.axis v) ∧
      LineTest K L u ∧ (LineTest K L v ∨ TransverseTrace K u v)

theorem TangentAxis.of_single (test : SingleAxis K L b) : TangentAxis K L b := by
  obtain ⟨x,hx,y,hy,span,fin,trace⟩ := test
  exact ⟨x,hx,y,hy,span,LineTest.of_axis fin,.inr trace⟩

theorem TangentAxis.of_origin (test : OriginAxes K L b) : TangentAxis K L b := by
  obtain ⟨x,hx,y,hy,span,a,c⟩ := test
  exact ⟨x,hx,y,hy,span,LineTest.of_axis a,.inl (LineTest.of_axis c)⟩

theorem TangentAxis.of_directions (test : TwoDirections K L b) : TangentAxis K L b := by
  obtain ⟨x,hx,y,hy,span,a,c⟩ := test
  exact ⟨x,hx,y,hy,span,LineTest.of_direction a,.inl (LineTest.of_direction c)⟩

theorem TangentAxis.expansion (test : TangentAxis K L b)
    (hK : Body K) (hL : Body L) (fact : Factorization K L f g)
    (div : TransformDivisor K h) (herm : ∀ z, h (bar z) = star (h z))
    (ht : FiniteType h) (an : AnalyticOnNhd ℂ h univ)
    (share : ∀ z, h z = 0 → g z = 0) (sb : ShiftBound h)
    (hk : StrictMono k) (growth : CenteredGrowth h k b) (hp : p ∈ summand b) :
    UniformExpansion (recentered h p) (horizontal b) := by
  obtain ⟨x,hx,y,hy,span,check,trace⟩ := test
  obtain ⟨s,a⟩ := check.finite hK hL fact div herm ht an share
  rcases trace with second | nondecay
  · obtain ⟨t,c⟩ := second.finite hK hL fact div herm ht an share
    have kill (z) (hz : h z = 0) : exponentialTransform K z = 0 := by
      rw [fact.left,share _ hz,mul_zero]
    obtain ⟨_,i⟩ := factor_along_translate a hK hx hp ht an herm sb hk growth kill
    obtain ⟨_,j⟩ := factor_along_translate c hK hy hp ht an herm sb hk growth kill
    exact expansion_of_two (analytic_recentered an p) i j span
  exact (expansion_iff_factor_translate s hx hy span nondecay hK div hp ht an herm sb hk growth).mpr a

end Matheron.Contact
