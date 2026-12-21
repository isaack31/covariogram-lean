import SingleContact
import PhaseShell

/-! A positive real part on a whole supporting face gives a strict
first-order lower bound. Only one fibre there has to contain two points. -/
open Set MeasureTheory Filter
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
variable {J : Set (X × Y)} {T : Set Y} {u : X} {s d : Y} {w : Y →L[ℝ] ℂ}

def positiveContact (J : Set (X × Y)) (u : X) (s : Y) (w : Y →L[ℝ] ℂ) :=
  ∃ a ∈ Prod.fst '' J, (∀ x ∈ Prod.fst '' J, ⟪u,x⟫ ≤ ⟪u,a⟫) ∧ (sliceAt J a).Nontrivial ∧
    ∀ p ∈ J, ⟪u,p.1⟫ = ⟪u,a⟫ → 0 < (Complex.exp (w (p.2+s))).re

omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem tightFace.positive (face : tightFace J T u s) (base : Body (Prod.fst '' J))
    (two : T.Nontrivial) (pos : ∀ z ∈ T, 0 < (Complex.exp (w z)).re) :
    positiveContact J u s w := by
  obtain ⟨a,ha,eq,hi⟩ := base.max_support 0 u
  simp only [sub_zero] at eq hi
  refine ⟨a,ha,hi,?_,?_⟩
  · rw [face a ha eq.symm]
    obtain ⟨x,hx,y,hy,ne⟩ := two
    exact ⟨x-s,⟨x,hx,rfl⟩,y-s,⟨y,hy,rfl⟩,fun e => ne (sub_left_inj.mp e)⟩
  · intro p hp ex
    have mem : p.2 ∈ shifted T s := by
      rw [← face p.1 ⟨p,hp,rfl⟩ (ex.trans eq.symm)]
      exact hp
    obtain ⟨z,hz,h⟩ := mem
    change z-s = p.2 at h
    rw [← h,sub_add_cancel]
    exact pos z hz

theorem positiveContact.lower (contact : positiveContact J u s w)
    (base : Body (Prod.fst '' J)) (k : IsCompact J) (v : Convex ℝ J)
    (dim : Module.finrank ℝ Y = 2)
    {y : X} (hy : y ∈ Prod.fst '' J) (full : (interior (sliceAt J y)).Nonempty) :
    ∃ b > (0:ℝ), ∀ᶠ t : ℝ in atTop, b ≤ t * (phaseMean J u s w t).re := by
  obtain ⟨a,ha,top,two,pos⟩ := contact
  obtain ⟨b,hb,mass⟩ := single_contact base k v dim ha top two hy full
  let g (z : Y) := (Complex.exp (w z)).re
  have cg : Continuous g := Complex.continuous_re.comp w.continuous.cexp
  let F (p : X × Y) := g (p.2+s)
  have cf : Continuous F := cg.comp (continuous_snd.add continuous_const)
  let H := J ∩ {p | ⟪u,p.1⟫ = ⟪u,a⟫}
  have kh : IsCompact H := k.inter_right (isClosed_eq (by fun_prop) continuous_const)
  obtain ⟨p,hp,e⟩ := ha
  have ne : H.Nonempty := ⟨p,hp,congrArg (fun x => ⟪u,x⟫) e⟩
  obtain ⟨z,hz,lo⟩ := kh.exists_isMinOn ne cf.continuousOn
  have hpz : 0 < F z := pos z hz.1 hz.2
  let c := F z / 2
  have hc : 0 < c := half_pos hpz
  let B := J ∩ {p | F p ≤ c}
  obtain ⟨l,hl,far⟩ : ∃ l < base.support 0 u, ∀ p ∈ B, ⟪u,p.1⟫ ≤ l := by
    have le := base.le_support 0 u (show a ∈ Prod.fst '' J from ⟨p,hp,e⟩)
    rw [sub_zero] at le
    by_cases nn : B.Nonempty
    · obtain ⟨m,hm,mx⟩ := (k.inter_right (isClosed_le cf continuous_const)).exists_isMaxOn
        nn ((innerSL ℝ u).continuous.comp continuous_fst).continuousOn
      refine ⟨⟪u,m.1⟫,lt_of_lt_of_le ?_ le,fun _ h => mx h⟩
      apply (top m.1 ⟨m,hm.1,rfl⟩).lt_of_ne
      intro eq
      exact (half_lt_self hpz).not_ge ((lo (show m ∈ H from ⟨hm.1,eq⟩)).trans hm.2)
    exact ⟨_,sub_lt_self _ zero_lt_one,fun m hm => (nn ⟨m,hm⟩).elim⟩
  have i := excessMass_integrable k (∅ : Set Y)
  unfold excessMass at i
  simp only [measureReal_empty,sub_zero] at i
  have bound : ∀ᶠ t in atTop, c*b/2 ≤ t * sectionMean J u s g t := by
    refine tilted_lower_local base i (sectionTest_integrable k s cg) hl hc hb ?_
      ((eventually_ge_atTop (2:ℝ)).mono mass)
    intro x _ ax
    have ks := sliceAt_compact k x
    have j : IntegrableOn (fun z => g (z+s)) (sliceAt J x) :=
      (cg.comp (continuous_id.add continuous_const)).continuousOn.integrableOn_compact ks
    have ic : IntegrableOn (fun _ : Y => c) (sliceAt J x) :=
      integrableOn_const ks.measure_lt_top.ne
    rw [mul_comm,← smul_eq_mul,← setIntegral_const]
    apply setIntegral_mono_on ic j ks.measurableSet
    intro w hw
    exact le_of_not_gt fun h => ax.not_ge (far (x,w) ⟨hw,h.le⟩)
  refine ⟨_,half_pos (mul_pos hc hb),?_⟩
  filter_upwards [bound] with t ht
  change _ ≤ t * Complex.reCLM (phaseMean J u s w t)
  rw [phaseMean_part k]
  exact ht

theorem no_positive_pair (base : Body (Prod.fst '' J)) (k : IsCompact J) (v : Convex ℝ J)
    (dim : Module.finrank ℝ Y = 2)
    {y : X} (hy : y ∈ Prod.fst '' J) (full : (interior (sliceAt J y)).Nonempty)
    (plus : positiveContact J u s w) (minus : positiveContact J (-u) d w) :
    ¬ phaseCancels J u s d w := by
  intro cancel
  obtain ⟨a,ha,pa⟩ := plus.lower base k v dim hy full
  obtain ⟨b,hb,pb⟩ := minus.lower base k v dim hy full
  have lim := (Complex.continuous_re.tendsto 0).comp cancel
  rw [Complex.zero_re] at lim
  apply (add_pos ha hb).not_ge
  apply ge_of_tendsto lim
  filter_upwards [pa,pb] with t ta tb
  simp only [Function.comp_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,Complex.add_re,mul_add]
  exact add_le_add ta tb

end Matheron.Boundary
