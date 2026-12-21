import FiniteGrid
import PlaneIncrements
import RealSlice
import RealRays
import SpectralPairs

/-! Slope polynomials on real tilts yield the complex four-sum identity.
The degrees and the sampling sets are independent of the tilt, but the
polynomial coefficients need not even be continuous in it. -/
open Set MeasureTheory Filter Polynomial Matheron.Contact Matheron.Liu
open scoped Topology Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.Boundary

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "V" => E →L[ℝ] ℂ

/-- Only the germ on the space of real covectors is required. -/
theorem fourSum_of_real_germ {A B C D : Set E}
    (ac : Body (A+C)) (ad : Body (A+D)) (bc : Body (B+C)) (bd : Body (B+D))
    (germ : ∀ᶠ v in 𝓝 (0:E), laplace (A+C) v * laplace (B+D) v =
      laplace (A+D) v * laplace (B+C) v) : FourSum A B C D := by
  let F (z : V) := exponentialTransform (A+C) z * exponentialTransform (B+D) z
  let G (z : V) := exponentialTransform (A+D) z * exponentialTransform (B+C) z
  have f : AnalyticOnNhd ℂ F univ := (transform_entire ac).mul (transform_entire bd)
  have g : AnalyticOnNhd ℂ G univ := (transform_entire ad).mul (transform_entire bc)
  let realPart (w : V) := (InnerProductSpace.toDual ℝ E).symm (Complex.reCLM.comp w)
  have cont : Continuous realPart := (InnerProductSpace.toDual ℝ E).symm.continuous.comp
    ((ContinuousLinearMap.compL ℝ E ℂ ℝ) Complex.reCLM).continuous
  have lim : Tendsto realPart (𝓝 0) (𝓝 0) := by
    simpa [realPart] using cont.tendsto 0
  have near : ∀ᶠ w in 𝓝 (0:V), F w - G w = 0 := by
    apply real_slice_identity (by ext1 x; simp [bar_apply])
      ((f 0 (mem_univ _)).sub (g 0 (mem_univ _)))
    filter_upwards [lim.eventually germ] with w hw fixed
    have eq : w = axis (realPart w) := by
      ext1 z
      change w z = (⟪(InnerProductSpace.toDual ℝ E).symm (Complex.reCLM.comp w),z⟫ : ℂ)
      rw [InnerProductSpace.toDual_symm_apply]
      exact (real_form fixed z).symm
    have real (K : Set E) : exponentialTransform K (axis (realPart w)) =
        (laplace K (realPart w) : ℂ) := by
      unfold exponentialTransform laplace
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (Eventually.of_forall fun x =>
        (Complex.ofReal_exp ⟪realPart w,x⟫).symm)
    change F w - G w = 0
    unfold F G
    rw [eq,real,real,real,real,
      ← Complex.ofReal_mul,← Complex.ofReal_mul,hw,sub_self]
  exact fun z => f.eqOn_of_preconnected_of_eventuallyEq g isPreconnected_univ
    (mem_univ 0) (near.mono fun _ h => sub_eq_zero.mp h) (mem_univ z)

variable {ι κ : Type*} {x : ι → ℝ} {y : κ → ℝ} {A : ι → Set E} {B : κ → Set E}
    {d e : ℕ}

/-- The real polynomial matrix of contact transforms, locally at zero. -/
def ContactMatrix (x : ι → ℝ) (y : κ → ℝ) (A : ι → Set E) (B : κ → Set E)
    (d e : ℕ) : Prop :=
  ∀ᶠ v in 𝓝 (0:E), ∃ (p : ι → ℝ[X]) (q : κ → ℝ[X]),
    (∀ i, (p i).natDegree ≤ d) ∧ (∀ j, (q j).natDegree ≤ e) ∧
    ∀ i j, laplace (A i + B j) v = (p i).eval (y j) * (q j).eval (x i)

/-- The four target indices need not be among the samples. -/
theorem ContactMatrix.fourSum (grid : ContactMatrix x y A B d e)
    (body : ∀ i j, Body (A i + B j)) {r : ι} {b : κ}
    (row : Copies x A r ((d+1)*e+1)) (col : Copies y B b (d+1))
    (i k : ι) (j l : κ) : FourSum (A i) (A k) (B j) (B l) := by
  apply fourSum_of_real_germ (body i j) (body i l) (body k j) (body k l)
  filter_upwards [grid] with v hv
  obtain ⟨p,q,dp,dq,fac⟩ := hv
  exact finite_rectangles (Z := fun C D => laplace (C+D) v) fac dp dq row col
    (fun u => ((body u b).laplace_pos v).ne') i k j l

/-- Countable shape ranges and uncountable slope ranges supply the samples. -/
theorem ContactMatrix.of_countable (grid : ContactMatrix x y A B d e)
    (body : ∀ i j, Body (A i + B j))
    (mx : ¬ (range x).Countable) (my : ¬ (range y).Countable)
    (ca : (range A).Countable) (cb : (range B).Countable)
    (i k : ι) (j l : κ) : FourSum (A i) (A k) (B j) (B l) := by
  obtain ⟨r,hr⟩ := exists_recurs mx ca
  obtain ⟨b,hb⟩ := exists_recurs my cb
  exact grid.fourSum body (hr.copies _) (hb.copies _) i k j l

open Matheron.Mean Matheron.Spectrum in
/-- Under the four radial laws, variation on both sides is impossible.
No law is required beyond the particular four sums being tested. -/
theorem ContactMatrix.rigid {C : ι → Figure} {T : κ → Figure}
    (grid : ContactMatrix x y (fun i => (C i : Set Plane)) (fun j => (T j : Set Plane)) d e)
    (body : ∀ i j, Body (↑(C i + T j) : Set Plane)) {r : ι} {b : κ}
    (row : Copies x (fun i => (C i : Set Plane)) r ((d+1)*e+1))
    (col : Copies y (fun j => (T j : Set Plane)) b (d+1))
    (i k : ι) (j l : κ)
    (a : RadialLaw (C i + T j)) (b' : RadialLaw (C k + T l))
    (c : RadialLaw (C i + T l)) (d' : RadialLaw (C k + T j)) :
    C i = C k ∨ T j = T l :=
  fourSum_cancel (grid.fourSum body row col i k j l) a b' c d'
    (vol_pos (body i j)) (vol_pos (body k l))

end Matheron.Boundary
