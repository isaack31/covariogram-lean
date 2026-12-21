import ChordBands
import GridDensity
import RootPersistence

/-! All complex radial zeros are real, even on a line passing through
an integer hit. The support sphere has only countably many exceptional
directions. The same generating set works at every level. -/
open Set MeasureTheory Filter ConvexBody Matheron.FourRays Matheron.Mean
  Matheron.Liu Matheron.Spectrum
open scoped Pointwise RealInnerProductSpace Topology
noncomputable section
namespace Matheron.DoubleTilt

variable {S : Set Plane} {w : Plane}

private theorem generators (body : Body S) (sym : -S = S) :
    ∃ V, S = convexHull ℝ V ∧
      ∀ u, supportValue S 0 u = 1 → ∀ j : ℕ, 0 < j →
        radialValue (exponentialTransform S) u j = 0 → (j:ℝ) • u ∈ vertexPhases V := by
  let K := Surface.body body
  have unit (u : Plane) (hu : supportValue S 0 u = 1) : K.innerSupportFun u = 1 := by
    rw [support_eq]; exact hu
  by_cases finite : FiniteHull S
  · obtain ⟨V,fin,hull⟩ := finite
    have ext : (S.extremePoints ℝ).Finite := fin.subset (by
      rw [hull]
      exact extremePoints_convexHull_subset (𝕜 := ℝ))
    have gen := (closure_convexHull_extremePoints body.compact body.convex).symm
    rw [(ext.isClosed_convexHull ℝ).closure_eq] at gen
    exact ⟨_,gen,fun u hu j hj => (unit_grid body sym (unit u hu) j hj).2⟩
  refine ⟨S,body.convex.convexHull_eq.symm,?_⟩
  intro u hu j hj hit
  obtain ⟨_,e,_,panel,c,pc,eq⟩ := axis_profile (K := K) body sym (unit_nonzero (unit u hu))
  have inter := panel.interlaces (fun f => finite (FiniteHull.pull e f))
  have line := eq j
  rw [unit u hu,one_mul] at line
  rw [← Complex.ofReal_natCast,radial_real_parameter] at hit
  have z := Complex.ofReal_eq_zero.mp (line.symm.trans hit)
  exact (inter.2.1 j hj ((mul_eq_zero.mp z).resolve_left pc.ne')).elim

/-- This covers polygons and nonpolygons. At an integral hit all
generators project to integers of one parity. -/
theorem chord_zeros (body : Body S) (sym : -S = S) :
    ChordZeros S := by
  obtain ⟨V,hull,phase⟩ := generators body sym
  obtain ⟨h,val,pos,bd⟩ := support_norm body sym
  have gap := integer_gap body hull val pos bd
  have dim : 1 < Module.rank ℝ Plane := by
    apply Module.one_lt_rank_of_one_lt_finrank
    rw [finrank_euclideanSpace_fin]
    decide
  let A := exponentialTransform S
  have an := transform_entire body
  have ca : Continuous A := continuous_iff_continuousAt.mpr fun x =>
    (an x (mem_univ _)).continuousAt
  have cf : Continuous fourierAxis := by unfold fourierAxis; fun_prop
  have ct : Continuous (Function.uncurry (radialValue A)) :=
    ca.comp (continuous_snd.smul (cf.comp continuous_fst))
  have d (u : Plane) : Differentiable ℂ (radialValue A u) :=
    fun z => ((an _ (mem_univ _)).differentiableAt.comp z
      (along (fourierAxis u)).differentiableAt)
  have orig (u : Plane) : radialValue A u 0 ≠ 0 := by
    have e : (0:ℂ) • fourierAxis u = 0 := zero_smul ℂ (fourierAxis u)
    unfold radialValue A
    rw [e]
    simp [exponentialTransform,Complex.real_smul,(vol_pos body).ne']
  refine ⟨V,hull,fun u hu => ⟨?_,?_⟩⟩
  · apply real_zeros_of_frequent ct d (orig u)
    apply (frequent_free_level dim pos gap ((val u).trans hu)).mono
    rintro v ⟨hv,free⟩
    have one : supportValue S 0 v = 1 := (val v).symm.trans hv
    have k : (Surface.body body).innerSupportFun v = 1 := by rw [support_eq]; exact one
    exact real_off_grid body sym k fun j hj hit => free j hj (phase v one j hj hit)
  intro j hit
  rcases Nat.eq_zero_or_pos j with rfl|pj
  · rw [Nat.cast_zero] at hit
    exact (orig u hit).elim
  exact phase u hu j pj hit

/-- Only the eventual allocation of the positive tail of one
direction remains for this sufficient polygon test. -/
theorem polygon_test_of_tails (tails : ∀ S : Set Plane, Body S → -S = S →
    FiniteHull S → ¬ FourHull S → SingleTail S) : PolygonRayTest :=
  polygon_test_of_chords fun S b s f bad => ⟨chord_zeros b s,tails S b s f bad⟩

end Matheron.DoubleTilt
