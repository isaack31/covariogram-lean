import PairedTest
import PositiveLaw

/-! One probability for all the tests. The separating functional acts
on the boundary itself. No measurable family of translations is used. -/
open Set MeasureTheory Filter Matheron.Liu
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
variable {J : Set (X × Y)} {T : Set Y} {u : X} {s d : Y} {g h : Y → ℝ}

private def traceSpace (k : IsCompact J) (kt : IsCompact T) (u : X) (s d : Y) :
    Submodule ℝ C(↥(frontier T),ℝ) where
  carrier := {f | ∃ g : Y → ℝ, PairedTest J T u s d g ∧ ∀ z : ↥(frontier T), g z = f z}
  zero_mem' := by
    refine ⟨fun _ => 0,⟨continuous_const,by simp,?_⟩,fun _ => rfl⟩
    simp [sectionMean,tiltedMean,sectionTest]
  add_mem' := by
    rintro f h ⟨g,p,eg⟩ ⟨j,q,ej⟩
    exact ⟨_,p.add q k kt,fun z => by simp [eg z,ej z]⟩
  smul_mem' := by
    rintro a f ⟨g,p,eg⟩
    exact ⟨_,p.smul a,fun z => by simp [eg z]⟩

theorem shell_law (base : Body (Prod.fst '' J)) (k : IsCompact J)
    (kt : IsCompact T) (nt : T.Nonempty) (all : fits J T)
    (plus : tightFace J T u s) (minus : tightFace J T (-u) d)
    (mp : detectable J T u) (mm : detectable J T (-u)) :
    ∃ μ : Measure ↥(frontier T), IsProbabilityMeasure μ ∧
      ∀ g, PairedTest J T u s d g → (∫ z, g z ∂μ) = 0 := by
  let : CompactSpace ↥(frontier T) := isCompact_iff_compactSpace.mp (kt.of_isClosed_subset isClosed_frontier kt.isClosed.frontier_subset)
  have bad : ∀ f ∈ traceSpace k kt u s d, ∃ z, f z ≤ 0 := by
    rintro f ⟨g,p,eq⟩
    obtain ⟨z,hz,h⟩ := p.nonpositive base k kt nt all plus minus mp mm
    exact ⟨⟨z,hz⟩,(eq ⟨z,hz⟩).symm.trans_le h⟩
  obtain ⟨μ,prob,zero⟩ := positive_law _ bad
  refine ⟨μ,prob,fun g p => ?_⟩
  exact zero ⟨fun z => g z,p.cont.comp continuous_subtype_val⟩ ⟨g,p,fun _ => rfl⟩

/-- Strict dual bound for the same paired tests. Only traces on the
boundary enter the separation, even when the allowed shifts vary. -/
theorem shell_majorant (base : Body (Prod.fst '' J)) (k : IsCompact J)
    (kt : IsCompact T) (nt : T.Nonempty) (all : fits J T)
    (plus : tightFace J T u s) (minus : tightFace J T (-u) d)
    (mp : detectable J T u) (mm : detectable J T (-u)) (ch : Continuous h)
    (neg : ∀ μ : Measure ↥(frontier T), IsProbabilityMeasure μ →
      (∀ g, PairedTest J T u s d g → (∫ z, g z ∂μ) = 0) → (∫ z, h z ∂μ) < 0) :
    ∃ g, PairedTest J T u s d g ∧ ∀ z ∈ frontier T, h z < g z := by
  let : CompactSpace ↥(frontier T) :=
    isCompact_iff_compactSpace.mp (kt.of_isClosed_subset isClosed_frontier kt.isClosed.frontier_subset)
  let H : C(↥(frontier T),ℝ) := ⟨fun z => h z,ch.comp continuous_subtype_val⟩
  let S := traceSpace k kt u s d
  let V := S ⊔ Submodule.span ℝ {H}
  obtain ⟨f,hf,pos⟩ : ∃ f ∈ V, ∀ z, 0 < f z := by
    by_contra! bad
    obtain ⟨μ,pm,zero⟩ := positive_law V bad
    have low := neg μ pm (fun g p =>
      zero ⟨fun z => g z,p.cont.comp continuous_subtype_val⟩
        (Submodule.mem_sup_left (show _ ∈ S from ⟨g,p,fun _ => rfl⟩)))
    exact low.ne (zero H (Submodule.mem_sup_right (Submodule.subset_span (mem_singleton H))))
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hf
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  obtain ⟨g,p,eq⟩ := hv
  obtain ⟨μ,pm,law⟩ := shell_law base k kt nt all plus minus mp mm
  have int (f : C(↥(frontier T),ℝ)) : Integrable f μ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have strict : 0 < ∫ z, (v + c • H) z ∂μ := by
    apply (integral_pos_iff_support_of_nonneg (fun z => (pos z).le) (int _)).mpr
    have all : Function.support (fun z => (v + c • H) z) = univ :=
      eq_univ_of_forall (fun z => (pos z).ne')
    rw [all,measure_univ]
    exact zero_lt_one
  have vz : (∫ z, v z ∂μ) = 0 := by simp_rw [← eq]; exact law g p
  change 0 < ∫ z, v z + (c • H) z ∂μ at strict
  rw [integral_add (int v) (int _),vz,zero_add] at strict
  change 0 < ∫ z, c * h z ∂μ at strict
  rw [integral_const_mul] at strict
  have pc := neg_pos.mpr (neg_of_mul_pos_left strict (neg μ pm law).le)
  refine ⟨_,p.smul (-c)⁻¹,fun z hz => ?_⟩
  have hi := pos ⟨z,hz⟩
  change 0 < v ⟨z,hz⟩ + c * h z at hi
  rw [← eq] at hi
  change h z < (-c)⁻¹ * g z
  rw [lt_inv_mul_iff₀ pc]
  linarith

end Matheron.Boundary
