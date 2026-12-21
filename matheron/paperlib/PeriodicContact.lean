import SegmentPeriod
import PositiveContact
import ThickInterior

/-! A single frequency rules out transverse segment contacts when
the added segment has one nonconstant period at that frequency. -/
open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
variable {J : Set (X × Y)} {T : Set Y} {u : X} {s d : Y} {w : Y →L[ℝ] ℂ}

omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem sweep_base (J : Set (X × Y)) (a : Y) :
    Prod.fst '' sweep J (0,a) 1 = Prod.fst '' J := by
  ext x
  constructor
  · rintro ⟨p,⟨r,_,h⟩,rfl⟩
    exact ⟨_,h,by simp⟩
  rintro ⟨p,hp,rfl⟩
  exact ⟨p,⟨0,⟨le_rfl,zero_le_one⟩,by simpa using hp⟩,rfl⟩

theorem phaseMean_sweep (k : IsCompact J) (v : Convex ℝ J) (u : X) (s : Y)
    {a : Y} (nz : w a ≠ 0) (period : Complex.exp (w a) = 1) (t : ℝ) :
    phaseMean (sweep J (0,a) 1) u s w t = phaseMean J u s w t := by
  let : (volume : Measure (X × Y)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let F (p : X × Y) := Real.exp ⟪t • u,p.1⟫ • Complex.exp (w (p.2+s))
  have cf : Continuous F :=
    (Real.continuous_exp.comp ((innerSL ℝ (t • u)).continuous.comp continuous_fst)).smul
      (w.continuous.comp (continuous_snd.add continuous_const)).cexp
  have tw (r : ℝ) (p : X × Y) : F (p+r • ((0:X),a)) = Complex.exp (r • w a) * F p := by
    change Real.exp ⟪t • u,p.1+r • (0:X)⟫ • Complex.exp (w (p.2+r • a+s)) = _
    rw [smul_zero,add_zero,add_right_comm, map_add w (p.2+s),map_smul,Complex.exp_add]
    unfold F
    simp only [Complex.real_smul]
    ring
  unfold phaseMean
  rw [sweep_base]
  exact congrArg (fun z : ℂ => (laplace (Prod.fst '' J) (t • u))⁻¹ • z)
    (period_integral (μ := volume) k v cf tw nz period)

theorem no_periodic_pair (base : Body (Prod.fst '' J)) (k : IsCompact J) (v : Convex ℝ J)
    (dim : Module.finrank ℝ Y = 2)
    {y : X} (hy : y ∈ Prod.fst '' J) (full : (interior (sliceAt J y)).Nonempty)
    (plus : positiveContact J u s w) (minus : positiveContact J (-u) d w)
    {a : Y} (nz : w a ≠ 0) (period : Complex.exp (w a) = 1) :
    ¬ phaseCancels (sweep J (0,a) 1) u s d w := by
  unfold phaseCancels
  simp_rw [phaseMean_sweep k v _ _ nz period]
  exact no_positive_pair base k v dim hy full plus minus

open Module
local notation "E" => EuclideanSpace ℝ (Fin 6)
variable {K P Q : Set E} {p : E →ₗ[ℝ] X}
  {q : E →ₗ[ℝ] ↥(commonPlane P Q)} {C : Set ↥(commonPlane P Q)}

theorem thick_sweep (a : commonPlane P Q) :
    thickChart P p q (sweep C a 1) = sweep (thickChart P p q C) (0,a) 1 := by
  ext z
  constructor
  · rintro ⟨⟨x,b⟩,⟨hx,⟨r,hr,hb⟩⟩,rfl⟩
    refine ⟨r,hr,(x,b-r • a),⟨hx,hb⟩,?_⟩
    change (p x,q x+(b-r • a)) = (p x-r • (0:X),q x+b-r • a)
    rw [smul_zero,sub_zero,add_sub_assoc]
  rintro ⟨r,hr,⟨x,b⟩,⟨hx,hb⟩,e⟩
  change (p x,q x+b) = z-r • ((0:X),a) at e
  refine ⟨(x,b+r • a),⟨hx,r,hr,by simpa using hb⟩,?_⟩
  rw [← sub_add_cancel z (r • ((0:X),a)),← e]
  change (p x,q x+(b+r • a)) = (p x+r • (0:X),q x+b+r • a)
  rw [smul_zero,add_zero,add_assoc]

theorem no_periodic_thickening (hK : Body K) (sum : K = P+Q)
    (k : IsCompact P) (v : Convex ℝ P) (dq : finrank ℝ (directions Q) = 4)
    (dim : finrank ℝ (commonPlane P Q) = 2)
    (ker : LinearMap.ker p = directions Q) (ret : ∀ z : commonPlane P Q, q z = z)
    (kc : IsCompact C) (vc : Convex ℝ C) (nc : C.Nonempty)
    {s d a : commonPlane P Q} {w : ↥(commonPlane P Q) →L[ℝ] ℂ}
    (plus : positiveContact (thickChart P p q C) u s w)
    (minus : positiveContact (thickChart P p q C) (-u) d w)
    (nz : w a ≠ 0) (period : Complex.exp (w a) = 1) :
    ¬ phaseCancels (thickChart P p q (sweep C a 1)) u s d w := by
  obtain ⟨y,hy,full⟩ := thick_interior hK sum v dq dim ker ret nc
  have base : Body (Prod.fst '' (thickChart P p q C)) := by
    rw [thick_base nc]
    exact projected_body hK sum k v dq ker
  rw [thick_sweep]
  exact no_periodic_pair base (thick_compact k kc) (thick_convex v vc)
    dim hy full plus minus nz period

end Matheron.Boundary
