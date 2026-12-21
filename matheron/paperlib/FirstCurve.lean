import BranchZeros
import ContactProduct
import TransverseRows

/-! A common template at two compatible affine sections. The two
boundary probabilities are chosen once, before the frequency. -/
open Set MeasureTheory Filter Polynomial Matheron.Contact Matheron.Liu
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Boundary
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
local notation "X₄" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (E ≃L[ℝ] (X₂ × X₄))
variable {K L : Set E} {f g : V → ℂ} {p q : E} {n l : ℕ}

structure BaseContact (K : Set E) where
  frame : Frame
  dir : X₂
  x : X₂
  body : Body (Prod.fst '' (frame '' K))
  unique : ∀ y ∈ Prod.fst '' (frame '' K), ⟪dir,y⟫ = body.support 0 dir → y = x
  pos : 0 < volume.real (sec4 (frame '' K) x)
  avg : Tendsto (tiltedMean (Prod.fst '' (frame '' K)) dir
    (fun y => volume.real (sec4 (frame '' K) y))) atTop (𝓝 (volume.real (sec4 (frame '' K) x)))

def BaseContact.axis (a : BaseContact K) := baseAxis a.frame a.dir

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {T : Set Y} {a b : BaseContact K}

/-- A chart of the section at a, projected in the coordinates of b. -/
structure CrossSection (a b : BaseContact K) (T : Set Y) where
  e : X₄ ≃L[ℝ] (X₂ × Y)
  r : X₂ × Y
  J : Set (X₂ × Y)
  s : Y
  d : Y
  image : J = (fun y => e y - r) '' sec4 (a.frame '' K) a.x
  horiz : ∀ y, (e y).1 = (b.frame (a.frame.symm (0,y))).1
  shift : Prod.fst '' J = (fun y => y - ((b.frame (a.frame.symm (a.x,0))).1+r.1)) ''
    (Prod.fst '' (b.frame '' K))
  base : Body (Prod.fst '' J)
  compact : IsCompact J
  copies : fits J T
  plus : tightFace J T b.dir s
  minus : tightFace J T (-b.dir) d

namespace CrossSection

def Vertical (A : CrossSection a b T) (w : V) (ξ : Y →L[ℝ] ℂ) : Prop :=
  ∀ y, w (a.frame.symm (0,y)) = ξ (A.e y).2

def Excess (A : CrossSection a b T) : Prop :=
  detectable A.J T b.dir ∧ detectable A.J T (-b.dir)

omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem horizontal (A : CrossSection a b T) (y : X₄) :
    b.axis (a.frame.symm (0,y)) = (⟪b.dir,(A.e y).1⟫:ℂ) := by
  rw [A.horiz]
  rfl

omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem mass (A : CrossSection a b T) (hK : Body K) :
    AxisMass K b.axis (Prod.fst '' A.J) b.dir
      (b.axis (a.frame.symm (a.x,0)) + (⟪b.dir,A.r.1⟫:ℂ)) := by
  have h := axis_mass b.frame hK b.body b.x _ b.unique b.pos b.avg A.shift
  rw [inner_add_right,Complex.ofReal_add] at h
  exact h

theorem cancel (A : CrossSection a b T) (hK : Body K) (kt : IsCompact T)
    {w : V} {ξ : Y →L[ℝ] ℂ} (vert : A.Vertical w ξ) (ag : AnalyticOnNhd ℂ g univ)
    {P : ℂ → ℂ[X]} (row : TiltRow K f g p q b.axis a.axis n l w (fibreRatio K a.frame a.x) P)
    (live : (P 0).coeff n ≠ 0) (zero : (P 1).coeff n = 0) :
    phaseCancels A.J b.dir A.s A.d ξ := by
  obtain ⟨B,ab,eB⟩ := fibre_phase_row a.frame a.x hK A.e A.r A.image A.horizontal vert
    a.pos ag row.product
  simpa only [one_smul] using phaseCancels.of_row A.base A.compact kt A.copies A.plus
    A.minus row.degree row.analytic ⟨0,live⟩ ab eB zero

theorem allocate (A : CrossSection a b T) (B : CrossSection b a T)
    (hK : Body K) (fact : Factorization K L f g) (kt : IsCompact T) (ht : 0 < volume.real T)
    (af : Along (recentered f p) b.axis n) (ag : Along (recentered g q) a.axis l)
    (nf : lineJet (recentered f p) n b.axis 0 ≠ 0) (ng : lineJet (recentered g q) l a.axis 0 ≠ 0)
    {w : V} {ξ : Y →L[ℝ] ℂ} (va : A.Vertical w ξ) (vb : B.Vertical w ξ)
    (zero : (∫ y in T, Complex.exp (ξ y)) = 0) :
    phaseCancels A.J b.dir A.s A.d ξ ∨ phaseCancels B.J a.dir B.s B.d ξ := by
  have lim (c : BaseContact K) (v : V) : Tendsto (fun t => shiftedTilt K c.axis t v)
      atTop (𝓝 (fibreRatio K c.frame c.x v)) :=
    shifted_fibre_limit c.frame hK c.body c.dir c.x c.unique c.pos c.avg v
  obtain ⟨P,Q,r,s⟩ := fact.paired_rows hK (baseAxis_real b.frame b.dir)
    (baseAxis_real a.frame a.dir) af ag nf ng w (lim a) (lim b)
  obtain ⟨c,v,nc,eq⟩ := contact_product a.frame a.x hK A.e A.r A.image A.horizontal
    va a.pos (A.mass hK) A.base A.compact kt A.copies A.plus r s ag
  have unit : (∫ y in T, Complex.exp (((0:ℂ) • ξ) y)) = (volume.real T : ℂ) := by
    simp [Complex.real_smul]
  have nz : (P 0).coeff n * (Q 0).coeff l ≠ 0 := by
    intro h
    apply Complex.ofReal_ne_zero.mpr ht.ne'
    rw [← unit,eq,h,mul_zero]
  have kill := eq 1
  rw [one_smul,zero] at kill
  rcases mul_eq_zero.mp ((mul_eq_zero.mp kill.symm).resolve_left
      (mul_ne_zero nc (Complex.exp_ne_zero _))) with hp|hq
  · exact Or.inl (A.cancel hK kt va fact.analyticB r (left_ne_zero_of_mul nz) hp)
  · exact Or.inr (B.cancel hK kt vb fact.analyticA s (right_ne_zero_of_mul nz) hq)

/-- The curve can be any real analytic family of area zeros carrying
a finite strict sign test. No assignment of its points is assumed. -/
theorem exclusion (A : CrossSection a b T) (B : CrossSection b a T)
    (hK : Body K) (fact : Factorization K L f g) (kt : IsCompact T) (ht : 0 < volume.real T)
    (af : Along (recentered f p) b.axis n) (ag : Along (recentered g q) a.axis l)
    (nf : lineJet (recentered f p) n b.axis 0 ≠ 0) (ng : lineJet (recentered g q) l a.axis 0 ≠ 0)
    {u : ℝ → Y →L[ℝ] ℂ} (an : AnalyticOnNhd ℝ u univ) (test : SignTest T u)
    (zero : ∀ t, (∫ y in T, Complex.exp (u t y)) = 0)
    (lift : ∀ t, ∃ w, A.Vertical w (u t) ∧ B.Vertical w (u t)) :
    ¬ (A.Excess ∧ B.Excess) := by
  rintro ⟨ea,eb⟩
  have nt := nonempty_of_measureReal_ne_zero ht.ne'
  obtain ⟨μ,pm,ma⟩ := phase_law A.base A.compact kt nt A.copies A.plus A.minus ea.1 ea.2
  obtain ⟨ν,pn,mb⟩ := phase_law B.base B.compact kt nt B.copies B.plus B.minus eb.1 eb.2
  apply not_countable_univ (α := ℝ)
  refine ((test.countable kt an μ).union (test.countable kt an ν)).mono ?_
  intro t _
  obtain ⟨w,va,vb⟩ := lift t
  exact (A.allocate B hK fact kt ht af ag nf ng va vb (zero t)).imp (ma _) (mb _)

end CrossSection
end Matheron.Boundary
