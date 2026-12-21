import CopyShell
import TiltSupport
import Mathlib.MeasureTheory.Integral.Prod

/-! Test a boundary sign using the two *fixed* translations at the
supporting faces. A contained translated copy contributes exactly zero. -/
open Set MeasureTheory Filter Matheron.Liu
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
variable {J : Set (X × Y)} {T : Set Y} {u : X} {s d : Y} {g h : Y → ℝ}

def sectionTest (J : Set (X × Y)) (s : Y) (g : Y → ℝ) (x : X) :=
  ∫ z in sliceAt J x, g (z+s)

def excessMass (J : Set (X × Y)) (T : Set Y) (x : X) :=
  volume.real (sliceAt J x) - volume.real T

theorem sectionTest_integrable (k : IsCompact J) (s : Y) (cg : Continuous g) :
    IntegrableOn (sectionTest J s g) (Prod.fst '' J) := by
  exact (Matheron.Contact.fibreIntegral_bounds k
    (cg.comp (continuous_snd.add (continuous_const (y := s))))).1

theorem excessMass_integrable (k : IsCompact J) (T : Set Y) :
    IntegrableOn (excessMass J T) (Prod.fst '' J) := by
  have i := sectionTest_integrable k 0 (continuous_const (y := (1:ℝ)))
  have eq : sectionTest J 0 (fun _ => 1) = fun x => volume.real (sliceAt J x) := by
    ext x
    simp [sectionTest]
  rw [eq] at i
  exact i.sub (integrableOn_const (k.image continuous_fst).measure_lt_top.ne)

theorem shifted_volume (T : Set Y) (s : Y) : volume.real (shifted T s) = volume.real T := by
  have e : shifted T s = (-s) +ᵥ T := by
    simp only [shifted,sub_eq_add_neg,add_comm _ (-s)]
    rfl
  rw [e,measureReal_def,measure_vadd]
  rfl

theorem shell_lower (k : IsCompact J) (kt : IsCompact T) (cg : Continuous g)
    {x : X} {r : Y} (sub : shifted T r ⊆ sliceAt J x)
    (zero : (∫ z in shifted T r, g (z+s)) = 0)
    {c : ℝ} (low : ∀ z ∈ sliceAt J x \ shifted T r, c ≤ g (z+s)) :
    c * excessMass J T x ≤ sectionTest J s g x := by
  have ks := sliceAt_compact k x
  have ms := (shifted_compact kt r).measurableSet
  have i : IntegrableOn (fun z => g (z+s)) (sliceAt J x) :=
    (cg.comp (continuous_id.add continuous_const)).continuousOn.integrableOn_compact ks
  have ic : IntegrableOn (fun _ : Y => c) (sliceAt J x \ shifted T r) :=
    integrableOn_const (measure_lt_top_mono sdiff_subset ks.measure_lt_top).ne
  have h := setIntegral_mono_on ic (i.mono_set sdiff_subset) (ks.measurableSet.diff ms) low
  rw [setIntegral_const,smul_eq_mul,measureReal_sdiff sub ms ks.measure_lt_top.ne,
    shifted_volume,setIntegral_sdiff ms i sub,zero,sub_zero,mul_comm] at h
  exact h

def sectionMean (J : Set (X × Y)) (u : X) (s : Y) (g : Y → ℝ) :=
  tiltedMean (Prod.fst '' J) u (sectionTest J s g)

def detectable (J : Set (X × Y)) (T : Set Y) (u : X) :=
  ∃ b > (0:ℝ), ∀ᶠ t in atTop, b ≤ t * tiltedMean (Prod.fst '' J) u (excessMass J T) t

theorem tightFace.positive_test (face : tightFace J T u s) (base : Body (Prod.fst '' J))
    (k : IsCompact J) (kt : IsCompact T) (nt : T.Nonempty)
    (all : fits J T) (mass : detectable J T u)
    (cg : Continuous g) (zero : ∀ r : Y, (∫ z in shifted T r, g (z+s)) = 0)
    {c : ℝ} (hc : 0 < c) (pos : ∀ z ∈ frontier T, c < g z) :
    ∃ b > (0:ℝ), ∀ᶠ t in atTop, b ≤ t * sectionMean J u s g t := by
  obtain ⟨a,ha,near⟩ := face.shell base k kt nt cg pos
  obtain ⟨b,hb,bd⟩ := mass
  refine ⟨_,half_pos (mul_pos hc hb),tilted_lower_local base (excessMass_integrable k T)
    (sectionTest_integrable k s cg) ha hc hb ?_ bd⟩
  intro x hx ax
  obtain ⟨r,sub⟩ := all x hx
  exact shell_lower k kt cg sub (zero r) (near x hx ax r sub)

end Matheron.Boundary
