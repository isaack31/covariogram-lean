import ShellTest

/-! The tests vanishing on all translated copies and cancelling
to first order under opposite tilts form a real vector space. -/
open Set MeasureTheory Filter Matheron.Liu
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
variable {J : Set (X × Y)} {T : Set Y} {u : X} {s d : Y} {g h : Y → ℝ}

theorem sectionMean_add (k : IsCompact J) (cg : Continuous g) (ch : Continuous h)
    (u : X) (s : Y) (t : ℝ) :
    sectionMean J u s (g+h) t = sectionMean J u s g t + sectionMean J u s h t := by
  have add : sectionTest J s (g+h) = sectionTest J s g + sectionTest J s h := by
    ext x
    have j {f : Y → ℝ} (cf : Continuous f) : IntegrableOn (fun z => f (z+s)) (sliceAt J x) :=
      (cf.comp (continuous_id.add continuous_const)).continuousOn.integrableOn_compact
        (sliceAt_compact k x)
    exact integral_add (j cg) (j ch)
  have cw : Continuous (fun x : X => Real.exp ⟪t • u,x⟫) :=
    Real.continuous_exp.comp (innerSL ℝ (t • u)).continuous
  have i {f : Y → ℝ} (cf : Continuous f) := (sectionTest_integrable k s cf).continuousOn_mul
    cw.continuousOn (k.image continuous_fst)
  unfold sectionMean tiltedMean
  simp only [add,Pi.add_apply,mul_add,integral_add (i cg) (i ch),add_div]

theorem sectionMean_smul (c : ℝ) (u : X) (s : Y) (g : Y → ℝ) (t : ℝ) :
    sectionMean J u s (c • g) t = c * sectionMean J u s g t := by
  unfold sectionMean tiltedMean sectionTest
  simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul,mul_left_comm _ c,mul_div_assoc]

structure PairedTest (J : Set (X × Y)) (T : Set Y) (u : X) (s d : Y) (g : Y → ℝ) : Prop where
  cont : Continuous g
  zero : ∀ a r : Y, (∫ z in shifted T r, g (z+a)) = 0
  paired : Tendsto (fun t => t * (sectionMean J u s g t + sectionMean J (-u) d g t))
    atTop (𝓝 0)

theorem PairedTest.add (p : PairedTest J T u s d g) (q : PairedTest J T u s d h)
    (k : IsCompact J) (kt : IsCompact T) : PairedTest J T u s d (g+h) := by
  refine ⟨p.cont.add q.cont,?_,?_⟩
  · intro a r
    have i {f : Y → ℝ} (cf : Continuous f) : IntegrableOn (fun z => f (z+a)) (shifted T r) :=
      (cf.comp (continuous_id.add continuous_const)).continuousOn.integrableOn_compact
        (shifted_compact kt r)
    simp only [Pi.add_apply,integral_add (i p.cont) (i q.cont),p.zero,q.zero,add_zero]
  · have l := p.paired.add q.paired
    rw [add_zero] at l
    refine l.congr' (Eventually.of_forall fun t => ?_)
    simp only [sectionMean_add k p.cont q.cont]
    ring

theorem PairedTest.smul (p : PairedTest J T u s d g) (c : ℝ) : PairedTest J T u s d (c • g) := by
  refine ⟨continuous_const.smul p.cont,?_,?_⟩
  · intro a r
    simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul,p.zero,mul_zero]
  · have l := p.paired.const_mul c
    rw [mul_zero] at l
    refine l.congr' (Eventually.of_forall fun t => ?_)
    simp only [sectionMean_smul]
    ring

/-- The two fixed translations may differ. The little-o assumption is for
this test alone, with no uniformity over a family of frequencies. -/
theorem PairedTest.nonpositive (p : PairedTest J T u s d g) (base : Body (Prod.fst '' J))
    (k : IsCompact J) (kt : IsCompact T) (nt : T.Nonempty) (all : fits J T)
    (plus : tightFace J T u s) (minus : tightFace J T (-u) d)
    (mp : detectable J T u) (mm : detectable J T (-u)) :
    ∃ z ∈ frontier T, g z ≤ 0 := by
  by_contra! h
  obtain ⟨c,hc,pos⟩ : ∃ c > (0:ℝ), ∀ z ∈ frontier T, c < g z := by
    by_cases ne : (frontier T).Nonempty
    · obtain ⟨z,hz,lo⟩ := (kt.of_isClosed_subset isClosed_frontier kt.isClosed.frontier_subset).exists_isMinOn ne p.cont.continuousOn
      exact ⟨_,half_pos (h z hz),fun _ hy => (half_lt_self (h z hz)).trans_le (lo hy)⟩
    exact ⟨1,zero_lt_one,fun z hz => (ne ⟨z,hz⟩).elim⟩
  obtain ⟨a,ha,pa⟩ := plus.positive_test base k kt nt all mp p.cont (p.zero s) hc pos
  obtain ⟨b,hb,pb⟩ := minus.positive_test base k kt nt all mm p.cont (p.zero d) hc pos
  apply (add_pos ha hb).not_ge
  apply ge_of_tendsto p.paired
  filter_upwards [pa,pb] with t ta tb
  rw [mul_add]
  exact add_le_add ta tb

end Matheron.Boundary
