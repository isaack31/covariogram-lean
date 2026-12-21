import BranchCount
import RadialBodies
import CrossTransform
import FactorExchange

/-! Three nonpolygonal inputs suffice. Counting the shared branches
precludes a polygonal fourth factor, before applying pair rigidity. -/
open Set MeasureTheory ConvexBody Matheron.Mean Matheron.FourRays Matheron.Boundary
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.Spectrum
local notation "U" => ({0}ᶜ : Set Plane)
variable {A B C D : Figure}

private theorem inherits (b : Nonpolygon B) (sum : A+B = C+D)
    {s : ℝ} (hs : 1 ≤ s) (scale : ∀ u ∈ U, A.innerSupportFun u = s * C.innerSupportFun u) :
    ¬ FiniteHull (D : Set Plane) := by
  let T := (s-1) • C
  have split : D = B+T := by
    refine eq_support fun u hu => ?_
    have eq := congrArg (fun K : Figure => K.innerSupportFun u) sum
    simp only [innerSupportFun_add,scale u hu] at eq
    rw [innerSupportFun_add,show T = (s-1) • C from rfl,scale_support C (sub_nonneg.mpr hs)]
    linarith only [eq]
  intro f
  rw [split,coe_add] at f
  exact b.infinite (f.left B.convex T.convex T.isCompact T.nonempty)

/-- In an identity of products with three nonpolygonal factors, a
centred full-dimensional fourth body is necessarily nonpolygonal. -/
theorem fourth_nonpolygon (a : Nonpolygon A) (b : Nonpolygon B) (c : Nonpolygon C)
    (body : Body (D : Set Plane)) (sym : -(D : Set Plane) = D)
    (sum : A+B = C+D)
    (prod : ∀ w, Fibre.laplace (A : Set Plane) w * Fibre.laplace (B : Set Plane) w =
      Fibre.laplace (C : Set Plane) w * Fibre.laplace (D : Set Plane) w) : Nonpolygon D := by
  refine ⟨body,sym,?_⟩
  obtain ⟨p⟩ := a.law
  obtain ⟨q⟩ := b.law
  obtain ⟨r,br⟩ := strict_law c.body c.sym c.infinite
  have cover (n : ℕ) (u : Plane) (hu : u ∈ U) :
      (∃ j, r.r n u = p.r j u) ∨ ∃ j, r.r n u = q.r j u := by
    have pos : 0 < r.r n u :=
      pos_of_mul_pos_left (lt_trans (by positivity) (br n u hu).1.1) (r.pos u hu).le
    have eq := prod (frequency u (r.r n u))
    rw [(r.roots u hu _ pos).mpr ⟨n,rfl⟩,zero_mul,mul_eq_zero,
      p.roots u hu _ pos,q.roots u hu _ pos] at eq
    exact eq
  rcases r.toBands.count_matches p.toBands q.toBands isOpen_compl_singleton
      punctured_connected (fun n u hu => (br n u hu).1.1) cover with
      ⟨s,hs,scale⟩|⟨t,ht,scale⟩|⟨s,t,both⟩
  · exact inherits b sum hs scale
  · exact inherits a ((add_comm _ _).trans sum) ht scale
  have rel (u : Plane) (hu : u ∈ U) :
      D.innerSupportFun u = (s+t-1) * C.innerSupportFun u := by
    have eq := congrArg (fun K : Figure => K.innerSupportFun u) sum
    simp only [innerSupportFun_add,(both u hu).1,(both u hu).2] at eq
    linarith only [eq]
  obtain ⟨u,hu⟩ := punctured_connected.nonempty
  have pd : 0 < D.innerSupportFun u := by
    rw [support_eq]
    exact (panel_axis body sym hu).1
  have pos := pos_of_mul_pos_left (pd.trans_eq (rel u hu)) (r.pos u hu).le
  have dil : D = (s+t-1) • C := eq_support fun v hv =>
    (rel v hv).trans (scale_support C pos.le v).symm
  intro f
  apply c.infinite
  rw [dil,coe_smul] at f
  have g := f.smul (s := (s+t-1)⁻¹)
  rwa [inv_smul_smul₀ pos.ne'] at g

private theorem real_axis (K : Figure) (v : Plane) :
    Fibre.laplace (K : Set Plane) (Liu.axis v) = (laplace (K : Set Plane) v : ℂ) := by
  unfold Fibre.laplace laplace
  rw [← integral_complex_ofReal]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => (Complex.ofReal_exp ⟪v,x⟫).symm)

theorem real_product
    (prod : ∀ w, Fibre.laplace (A : Set Plane) w * Fibre.laplace (B : Set Plane) w =
      Fibre.laplace (C : Set Plane) w * Fibre.laplace (D : Set Plane) w) (v : Plane) :
    laplace (A : Set Plane) v * laplace (B : Set Plane) v =
    laplace (C : Set Plane) v * laplace (D : Set Plane) v := by
  have r := prod (Liu.axis v)
  simpa only [real_axis,← Complex.ofReal_mul,Complex.ofReal_inj] using r

theorem sum_of_product (a : Body (A : Set Plane)) (b : Body (B : Set Plane))
    (c : Body (C : Set Plane)) (d : Body (D : Set Plane))
    (prod : ∀ w, Fibre.laplace (A : Set Plane) w * Fibre.laplace (B : Set Plane) w =
      Fibre.laplace (C : Set Plane) w * Fibre.laplace (D : Set Plane) w) : A+B = C+D := by
  have eq := sum_support a b c d (real_product prod)
  refine eq_iff_supportFun_eq.mpr (funext fun f => ?_)
  obtain ⟨u,rfl⟩ := (InnerProductSpace.toDual ℝ Plane).surjective f
  rw [← innerSupportFun_eq_supportFun_toDual,← innerSupportFun_eq_supportFun_toDual,
    innerSupportFun_add,innerSupportFun_add,support_eq,support_eq,support_eq,support_eq,eq]

/-- The fourth body's symmetry follows already from the sum. -/
theorem symmetry_of_sum (sa : -(A : Set Plane) = A)
    (sb : -(B : Set Plane) = B) (sc : -(C : Set Plane) = C)
    (sum : A+B = C+D) : -(D : Set Plane) = D := by
  have same : (A : Set Plane) + B = (C : Set Plane) + D := congrArg (fun K : Figure => (K : Set Plane)) sum
  have neg := congrArg Neg.neg same
  rw [neg_add,neg_add,sa,sb,sc,same] at neg
  have eq : C+D = C+(-D) := SetLike.coe_injective neg
  have e : D = -D := eq_support fun u _ => by
    have h := congrArg (fun K : Figure => K.innerSupportFun u) eq
    simpa only [innerSupportFun_add,add_right_inj] using h
  exact congrArg (fun K : Figure => (K : Set Plane)) e.symm

theorem three_product (a : Nonpolygon A) (b : Nonpolygon B) (c : Nonpolygon C)
    (dn : Body (D : Set Plane)) (sym : -(D : Set Plane) = D) (sum : A+B = C+D)
    (prod : ∀ w, Fibre.laplace (A : Set Plane) w * Fibre.laplace (B : Set Plane) w =
      Fibre.laplace (C : Set Plane) w * Fibre.laplace (D : Set Plane) w) : (A = C ∧ B = D) ∨ (A = D ∧ B = C) := by
  have nd := fourth_nonpolygon a b c dn sym sum prod
  have areaEq : area A * area B = area C * area D := by
    have r := prod 0
    simp only [laplace_zero,← Complex.ofReal_mul,Complex.ofReal_inj] at r
    exact r
  exact radial_pair a.law.some b.law.some c.law.some nd.law.some
    (Liu.vol_pos a.body) (Liu.vol_pos b.body) sum areaEq prod

theorem reflected_product (a : Body (A : Set Plane)) (b : Body (B : Set Plane))
    (c : Body (C : Set Plane)) (d : Body (D : Set Plane))
    (sa : -(A : Set Plane) = A) (sb : -(B : Set Plane) = B) (sc : -(C : Set Plane) = C)
    (same : crossVolume (A : Set Plane) B = crossVolume (C : Set Plane) D) :
    Body (↑(-D) : Set Plane) ∧
    (∀ w, Fibre.laplace (A : Set Plane) w * Fibre.laplace (B : Set Plane) w =
      Fibre.laplace (C : Set Plane) w * Fibre.laplace (↑(-D) : Set Plane) w) ∧
    -(↑(-D) : Set Plane) = ↑(-D) := by
  have dn : Body (↑(-D) : Set Plane) := Liu.reflected_body d
  have prod (w : Plane →L[ℝ] ℂ) :
      Fibre.laplace (A : Set Plane) w * Fibre.laplace (B : Set Plane) w =
        Fibre.laplace (C : Set Plane) w * Fibre.laplace (↑(-D) : Set Plane) w := by
    have p := cross_product a b w
    have q := cross_product c dn w
    rw [sb,same] at p
    simp only [coe_neg,neg_neg] at q
    exact p.symm.trans q
  have sum := sum_of_product a b c dn prod
  exact ⟨dn,prod,symmetry_of_sum sa sb sc sum⟩

/-- Equality of cross covariograms. Three bodies are centred
nonpolygons. The fourth need only be a convex body with interior. -/
theorem cross_pair (a : Nonpolygon A) (b : Nonpolygon B) (c : Nonpolygon C)
    (d : Body (D : Set Plane))
    (same : crossVolume (A : Set Plane) B = crossVolume (C : Set Plane) D) :
    (A = C ∧ B = D) ∨ (A = D ∧ B = C) := by
  obtain ⟨dn,prod,sym⟩ := reflected_product a.body b.body c.body d a.sym b.sym c.sym same
  have sum := sum_of_product a.body b.body c.body dn prod
  have matchPair := three_product a b c dn sym sum prod
  have neg : -D = D := SetLike.coe_injective (by simpa only [coe_neg,neg_neg] using sym.symm)
  rwa [neg] at matchPair

end Matheron.Spectrum
