import TiltSamples
import ContactRigidity

/-! Obtain the polynomial contact matrix from the original six-dimensional
transform along real, affine slope charts. Only the normalized product
must converge. The factors only need bounds at interpolation nodes. -/
open Filter Set Polynomial Matheron.Contact Matheron.Liu Matheron.Mean Matheron.FourRays
open scoped Topology Pointwise ComplexConjugate
noncomputable section
namespace Matheron.Boundary
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E₆ →L[ℝ] ℂ)
variable {ι κ : Type*} {K L : Set E₆} {H J : Set V} {f g : V → ℂ} {p q : E₆}
    {x : ι → ℝ} {y : κ → ℝ} {A : ι → Set Plane} {B : κ → Set Plane} {d e : ℕ}

structure TiltLine (H : Set V) where
  base : ℕ → V
  dir : ℕ → V
  horizontal : ∀ n, dir n ∈ H
  scale : ℕ → ℝ

def TiltLine.atSlope (R : TiltLine H) (n : ℕ) (s : ℝ) :=
  R.base n + (s:ℂ) • R.dir n

def TiltLine.value (R : TiltLine H) (h : V → ℂ) (n : ℕ) (s : ℝ) :=
  R.scale n * (h (R.atSlope n s)).re

private theorem TiltLine.limit (R : TiltLine H) {h : V → ℂ}
    (expan : ∀ i ∈ H, Along h i d) (bd : SampleBound d (R.value h))
    (U : Ultrafilter ℕ) (top : (U : Filter ℕ) ≤ atTop) :
    ∃ P : ℝ[X], P.natDegree ≤ d ∧ ∀ t,
      Tendsto (fun n => R.value h n t) U (𝓝 (P.eval t)) :=
  Contact.sample_limit bd (fun n =>
    (expan _ (R.horizontal n)).real_sample (R.base n) (R.scale n)) U top

/-- Two descriptions of the same real tilt, with one normalizing scalar
per row and one per column. No hypotheses about limits of f or g. -/
structure ContactTilts (K : Set E₆) (p q : E₆) (x : ι → ℝ) (y : κ → ℝ)
    (A : ι → Set Plane) (B : κ → Set Plane) (v : Plane)
    (R : ι → TiltLine H) (S : κ → TiltLine J) : Prop where
  agree : ∀ i j n, (R i).atSlope n (y j) = (S j).atSlope n (x i)
  real : ∀ i j n, bar ((R i).atSlope n (y j)) = (R i).atSlope n (y j)
  converge : ∀ i j, Tendsto (fun n => (R i).scale n * (S j).scale n *
      (recentered (exponentialTransform K) (p+q) ((R i).atSlope n (y j))).re)
    atTop (𝓝 (laplace (A i + B j) v))

private theorem real_part {z : V} (real : bar z = z)
    (herm : ∀ u, f (bar u) = conj (f u)) (p : E₆) : (recentered f p z).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  have h : recentered f p (bar z) = conj (recentered f p z) := by
    rw [recentered,recentered,herm,bar_apply,map_mul,← Complex.exp_conj,map_neg]
  exact h.symm.trans (congrArg (recentered f p) real)

private theorem dual_product (fac : Factorization K L f g) {z : V} (real : bar z = z) :
    (recentered (exponentialTransform K) (p+q) z).re =
      (recentered f p z).re * (recentered g q z).re := by
  have e : recentered (exponentialTransform K) (p+q) z =
      recentered f p z * recentered g q z := by
    rw [recentered,recentered,recentered,fac.left,map_add,neg_add,Complex.exp_add]
    ring
  rw [e,Complex.mul_re,real_part real fac.hermitianA,zero_mul,sub_zero]

/-- Joint limits of the physical transform give the matrix in Proposition 90.
The chosen nodes may depend on the row, column and vertical tilt. -/
theorem ContactMatrix.of_tilt_limits (fac : Factorization K L f g)
    (ef : ∀ i ∈ H, Along (recentered f p) i d) (eg : ∀ j ∈ J, Along (recentered g q) j e)
    (tilts : ∀ᶠ v in 𝓝 (0:Plane), ∃ (R : ι → TiltLine H) (S : κ → TiltLine J),
      ContactTilts K p q x y A B v R S ∧
      (∀ i, SampleBound d ((R i).value (recentered f p))) ∧
      (∀ j, SampleBound e ((S j).value (recentered g q)))) :
    ContactMatrix x y A B d e := by
  filter_upwards [tilts] with v hv
  obtain ⟨R,S,h,r,s⟩ := hv
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have top : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  choose P dp lp using fun i => (R i).limit ef (r i) U top
  choose Q dq lq using fun j => (S j).limit eg (s j) U top
  refine ⟨P,Q,dp,dq,fun i j => ?_⟩
  apply tendsto_nhds_unique ((h.converge i j).mono_left top)
  refine ((lp i (y j)).mul (lq j (x i))).congr' (Eventually.of_forall fun n => ?_)
  dsimp only [TiltLine.value]
  rw [← h.agree i j n,dual_product fac (h.real i j n)]
  ring


private theorem samples_of_infinite {R : ℕ → ℝ → ℝ} (inf : (range x).Infinite)
    (b : ∀ i, ∃ M, ∀ᶠ n in atTop, |R n (x i)| ≤ M) (d : ℕ) : SampleBound d R := by
  obtain ⟨s,sub,card⟩ := inf.exists_subset_card_eq (d+1)
  refine ⟨s,card,fun t ht => ?_⟩
  obtain ⟨i,rfl⟩ := sub ht
  exact b i

section
variable {C : ι → Figure} {T : κ → Figure}
local notation "R₀" => (fun i => (C i : Set Plane))
local notation "S₀" => (fun j => (T j : Set Plane))

/-- The countable, varying case of the contact comparison directly from
horizontal expansions, a normalized contact limit and pointwise bounds.
The physical limit and the bounds remain geometric hypotheses. -/
theorem polygonal_of_uniform_expansions (fac : Factorization K L f g)
    (ef : UniformExpansion (recentered f p) H) (eg : UniformExpansion (recentered g q) J)
    (tilts : ∀ᶠ v in 𝓝 (0:Plane), ∃ (R : ι → TiltLine H) (S : κ → TiltLine J),
      ContactTilts K p q x y R₀ S₀ v R S ∧
      (∀ i j, ∃ M, ∀ᶠ n in atTop, |(R i).value (recentered f p) n (y j)| ≤ M) ∧
      (∀ i j, ∃ M, ∀ᶠ n in atTop, |(S j).value (recentered g q) n (x i)| ≤ M))
    (body : ∀ i j, Body (R₀ i + S₀ j)) (sym : ∀ i j, -(R₀ i + S₀ j) = R₀ i + S₀ j)
    (mx : ¬ (range x).Countable) (my : ¬ (range y).Countable)
    (ca : (range R₀).Countable) (cb : (range S₀).Countable)
    (left : ¬ ∀ i k, C i = C k) (right : ¬ ∀ j l, T j = T l) :
    (∀ i, FiniteHull (R₀ i)) ∧ ∀ j, FiniteHull (S₀ j) := by
  obtain ⟨d,hd⟩ := ef
  obtain ⟨e,he⟩ := eg
  have grid : ContactMatrix x y R₀ S₀ d e := by
    refine ContactMatrix.of_tilt_limits (p := p) (q := q) (H := H) (J := J) fac hd he ?_
    filter_upwards [tilts] with v hv
    obtain ⟨R,S,h,r,s⟩ := hv
    exact ⟨R,S,h,fun i => samples_of_infinite (show (range y).Infinite from
      fun fin => my fin.countable) (r i) d,fun j =>
      samples_of_infinite (show (range x).Infinite from fun fin => mx fin.countable)
        (fun i => s i j) e⟩
  exact grid.polygonal_of_variation body sym mx my ca cb left right

end

end Matheron.Boundary
