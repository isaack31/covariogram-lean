import PairedRows
import FibreRows
import FibreAverage
import AutomaticZero

/-! The volume tilt on the second base fixes the normalization of the
two leading coefficients. This gives their common product at every
point of one line, including zeros of either coefficient. -/
open Set MeasureTheory Filter Polynomial Matheron.Contact Matheron.Liu
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Boundary
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
local notation "X₄" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (E ≃L[ℝ] (X₂ × X₄))
variable {K : Set E} {i j w : V} {u : X₂} {f g W : V → ℂ}
    {p q : E} {n l : ℕ} {P Q : ℂ → ℂ[X]}

/-- The shift is measured in the coordinates of the second base. -/
def AxisMass (K : Set E) (i : V) (D : Set X₂) (u : X₂) (a : ℂ) : Prop :=
  ∃ m : ℂ, m ≠ 0 ∧ Tendsto (fun t : ℝ => (laplace D (t • u) : ℂ)⁻¹ *
    Complex.exp (-((t:ℂ)*a)) * exponentialTransform K ((t:ℂ) • i)) atTop (𝓝 m)

theorem axis_mass (e : Frame) (hK : Body K) (hD : Body (Prod.fst '' (e '' K)))
    (x r : X₂) (face : ∀ y ∈ Prod.fst '' (e '' K), ⟪u,y⟫ = hD.support 0 u → y = x)
    (pos : 0 < volume.real (sec4 (e '' K) x))
    (avg : Tendsto (tiltedMean (Prod.fst '' (e '' K)) u
      (fun y => volume.real (sec4 (e '' K) y))) atTop (𝓝 (volume.real (sec4 (e '' K) x))))
    {D : Set X₂} (shift : D = (fun y => y-r) '' (Prod.fst '' (e '' K))) :
    AxisMass K (baseAxis e u) D u (⟪u,r⟫:ℂ) := by
  obtain ⟨c,nz,lim⟩ := fibre_limit_of_volume e hK hD u x face avg
  have den := lim 0
  have unit : fibreIntegral (e '' K) (fibreWeight e 0) x =
      (volume.real (sec4 (e '' K) x) : ℂ) := by
    simp [fibreIntegral,fibreWeight,Complex.real_smul]
  rw [unit] at den
  simp only [zero_add] at den
  refine ⟨_,mul_ne_zero nz (Complex.ofReal_ne_zero.mpr pos.ne'),den.congr (fun t => ?_)⟩
  have real (D : Set X₂) (v : X₂) : Fibre.laplace D (axis v) = (laplace D v : ℂ) := by
    unfold Fibre.laplace laplace
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall fun y => (Complex.ofReal_exp ⟪v,y⟫).symm)
  have tr : (laplace D (t • u) : ℂ) = Complex.exp (-((t:ℂ)*(⟪u,r⟫:ℂ))) *
      (laplace (Prod.fst '' (e '' K)) (t • u) : ℂ) := by
    rw [shift,← real,← real,← Complex.ofReal_mul,← real_inner_smul_left]
    exact Fibre.translate_laplace hD.compact (axis (t • u)) r
  rw [tr,mul_inv_rev, mul_assoc _ _ (Complex.exp _),inv_mul_cancel₀ (Complex.exp_ne_zero _),
    mul_one,div_eq_inv_mul]

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {J : Set (X₂ × Y)} {T : Set Y} {s : Y} {ℓ : Y →L[ℝ] ℂ}

private theorem combine_mass {x m c t a z h v : ℂ} (nz : m ≠ 0) :
    c * Complex.exp (z*(v-h)) *
      (x * Complex.exp (-(z*v)) / m * (t * Complex.exp (-a) * m)) =
      t * c * Complex.exp (-(a+z*h)) * x := by
  have e : Complex.exp (z*(v-h)) * Complex.exp (-(z*v)) * Complex.exp (-a) =
      Complex.exp (-(a+z*h)) := by
    rw [← Complex.exp_add,← Complex.exp_add]
    congr 1
    ring
  rw [← e]
  field_simp

theorem contact_product (e : Frame) (x : X₂) (hK : Body K)
    (b : X₄ ≃L[ℝ] (X₂ × Y)) (r : X₂ × Y)
    (image : J = (fun y => b y - r) '' sec4 (e '' K) x)
    (hi : ∀ y, i (e.symm (0,y)) = (⟪u,(b y).1⟫:ℂ))
    (hw : ∀ y, w (e.symm (0,y)) = ℓ (b y).2)
    (pos : 0 < volume.real (sec4 (e '' K) x))
    (mass : AxisMass K i (Prod.fst '' J) u (i (e.symm (x,0)) + (⟪u,r.1⟫:ℂ)))
    (base : Body (Prod.fst '' J)) (k : IsCompact J) (kt : IsCompact T)
    (all : fits J T) (plus : tightFace J T u s)
    (row : TiltRow K f g p q i j n l w (fibreRatio K e x) P)
    (other : TiltRow K g f q p j i l n w W Q) (ag : Along (recentered g q) j l) :
    ∃ c v : ℂ, c ≠ 0 ∧ ∀ z : ℂ, (∫ y in T, Complex.exp ((z • ℓ) y)) =
      c * Complex.exp (z*v) * ((P z).coeff n * (Q z).coeff l) := by
  obtain ⟨m,nm,lim⟩ := mass
  obtain ⟨c,nc,scale⟩ := fibre_phase_scale e x hK b r image hi hw pos
  let h := w (e.symm (x,0)) + ℓ r.2
  refine ⟨c*m,ℓ s+(w (p+q)-h),mul_ne_zero nc nm,fun z => ?_⟩
  have lz := ((row.paired_limit other ag z).mul lim).const_mul
    (c * Complex.exp (z*(w (p+q)-h)))
  have lp := lz.const_mul (Complex.exp (z*ℓ s))
  rw [mul_add z (ℓ s),Complex.exp_add]
  refine Eq.trans (tendsto_nhds_unique (plus.phase_limit base k kt all (z • ℓ))
    (lp.congr' ?_)) (by ring)
  filter_upwards [lim.eventually_ne nm] with t ht
  have ne : exponentialTransform K ((t:ℂ) • i) ≠ 0 :=
    right_ne_zero_of_mul (show _ * exponentialTransform K ((t:ℂ) • i) ≠ 0 from ht)
  rw [phaseMean_shift,scale]
  exact congrArg (fun y => Complex.exp (z*ℓ s) * y) (combine_mass ne)

end Matheron.Boundary
