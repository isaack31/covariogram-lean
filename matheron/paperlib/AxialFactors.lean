import RayZero
import ContactLaw
import ContactDivision
import TransverseContact

/-! A common factor in the inverse tilt cannot have a leading term
with positive logarithmic means on both sides of the transverse line.
No boundary limit is assumed for either of the two quotients. -/
open Set MeasureTheory Filter Module
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E" => EuclideanSpace ℝ (Fin 6)

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {J : Set (X × Y)} {s d : Y} {u : X} {w : Y →L[ℝ] ℂ}

theorem phaseCancels.of_top_zero {A B : Polynomial ℂ} {f g : ℝ → ℂ} {b : ℂ}
    (nz : B ≠ 0) (deg : A.degree ≤ B.degree) (zero : A.coeff B.natDegree = 0)
    (lf : Tendsto f atTop (𝓝 b)) (lg : Tendsto g atTop (𝓝 b))
    (plus : ∀ᶠ t : ℝ in atTop, phaseMean J u s w t = A.eval (t:ℂ) / B.eval (t:ℂ) * f t)
    (minus : ∀ᶠ t : ℝ in atTop, phaseMean J (-u) d w t = A.eval (-(t:ℂ)) / B.eval (-(t:ℂ)) * g t) :
    phaseCancels J u s d w := by
  refine phaseCancels.of_rational (deg.lt_of_ne ?_) lf lg plus minus
  intro e
  have na : A ≠ 0 := by
    intro h
    rw [h,Polynomial.degree_zero] at e
    exact nz (Polynomial.degree_eq_bot.mp e.symm)
  rw [← Polynomial.natDegree_eq_of_degree_eq e,Polynomial.coeff_natDegree] at zero
  exact Polynomial.leadingCoeff_ne_zero.mpr na zero

variable {K P Q : Set E} {p : E →ₗ[ℝ] X}
    {q : E →ₗ[ℝ] ↥(commonPlane P Q)} {T C : Set ↥(commonPlane P Q)}

theorem no_transverse_factors (hK : Body K) (sum : K = P+Q)
    (k : IsCompact P) (v : Convex ℝ P) (dq : finrank ℝ (directions Q) = 4)
    (dim : finrank ℝ (commonPlane P Q) = 2)
    (ker : LinearMap.ker p = directions Q) (ret : ∀ z : commonPlane P Q, q z = z)
    (kc : IsCompact C) (vc : Convex ℝ C) (nc : C.Nonempty)
    {s d a : commonPlane P Q} {ℓ : ↥(commonPlane P Q) →L[ℝ] ℂ}
    (kt : IsCompact T) (vt : Convex ℝ T) (o : 0 ∈ T) (two : T.Nontrivial)
    (area : 0 < volume.real (sweep T a 1)) (axis : ∀ z ∈ T, ℓ z = 0)
    (all : fits (thickChart P p q C) T)
    (plus : tightFace (thickChart P p q C) T u s)
    (minus : tightFace (thickChart P p q C) T (-u) d)
    {H : ℝ × ℂ → ℂ} (c : Continuous H)
    (der : ∀ z, DifferentiableAt ℝ (fun x => H (x,z)) 0)
    (ray : Liu.Ray (fun z => H (0,z))) {m n : Scales}
    (pos : 0 < m.avg (fun t => Liu.cutLog t (H (0,t))))
    (neg : 0 < n.avg (fun t => Liu.cutLog t (H (0,-(t:ℂ)))))
    {F G : ℝ → ℂ → ℂ} (af : ∀ᶠ t in atTop, Differentiable ℂ (F t))
    (ag : ∀ᶠ t in atTop, Differentiable ℂ (G t))
    (ep : ∀ᶠ t in atTop, ∀ z, phaseMean (thickChart P p q (sweep C a 1)) u s (z • ℓ) t =
      H (t⁻¹,z) * F t z)
    (em : ∀ᶠ t in atTop, ∀ z, phaseMean (thickChart P p q (sweep C a 1)) (-u) d (z • ℓ) t =
      H (-t⁻¹,z) * G t z) : False := by
  obtain ⟨z,hz⟩ := ray.zero_of_means pos neg
  obtain ⟨y,hy,full⟩ := thick_interior hK sum v dq dim ker ret nc
  have base : Body (Prod.fst '' (thickChart P p q C)) := by
    rw [thick_base nc]
    exact projected_body hK sum k v dq ker
  have no := no_transverse_cancellation base (thick_compact k kc) (thick_convex v vc)
    dim hy full kt vt o two area all plus minus (w := z • ℓ)
    (fun x hx => by simp [axis x hx])
  apply no
  simp_rw [thick_sweep] at ep em
  have swept := sweep_compact (thick_compact (p := p) (q := q) k kc) ((0:X),a) 1
  have dom : Body (Prod.fst '' sweep (thickChart P p q C) (0,a) 1) := by rwa [sweep_base]
  exact phaseCancels.of_division dom swept (sweep_compact kt _ _) (all.swept a) (plus.swept a)
    (minus.swept a) c (Complex.analyticOnNhd_univ_iff_differentiable.mpr ray.entire)
    ⟨0,ne_of_eq_of_ne ray.at_zero one_ne_zero⟩ af ag ep em hz (der z)

end Matheron.Boundary
