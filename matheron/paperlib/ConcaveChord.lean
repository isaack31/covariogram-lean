import ChordRepresentation
import ChordFirst

/-! Recover the measure of slope drops from a nonnegative concave
half-profile. The value at the far endpoint is immaterial. -/
open Set MeasureTheory Real Matheron.Contact
noncomputable section
namespace Matheron.Corner

structure RegularChord (p : ℝ → ℝ) : Prop where
  concave : ConcaveOn ℝ (Icc 0 1) p
  decreasing : AntitoneOn p (Icc 0 1)
  nonneg : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ p x
  nonflat : ¬ ∃ k : ℝ, ∀ s ∈ Ico (0:ℝ) 1, p s = k
  nontent : ¬ ∃ k : ℝ, ∀ s ∈ Ico (0:ℝ) 1, p s = k*(1-s)

variable {p : ℝ → ℝ}

theorem decreasing_profile (cc : ConcaveOn ℝ (Icc 0 1) p)
    (anti : AntitoneOn p (Icc 0 1)) (nn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ p x) :
    ∃ (c : ℝ) (ρ : Measure ℝ), 0 ≤ c ∧ SFinite ρ ∧
      Integrable (fun a : ℝ => 1-a) ρ ∧ (∀ᵐ a ∂ρ, a ∈ Icc (0:ℝ) 1) ∧
      ∀ x ∈ Ico (0:ℝ) 1, p x = c + ∫ a, 1-max x a ∂ρ := by
  let q (t : ℝ) := max (1-t) 0
  have inside : MapsTo q (Ioi (0:ℝ)) (Icc 0 1) := fun _ ht =>
    ⟨le_max_right _ _,max_le (sub_le_self _ (le_of_lt ht)) zero_le_one⟩
  have cv : ConvexOn ℝ (Ioi 0) q := by
    have h : Convex ℝ (Ioi (0:ℝ)) := convex_Ioi _
    exact ((convexOn_const (1:ℝ) h).sub (concaveOn_id h)).sup (convexOn_const 0 h)
  have conc : ConcaveOn ℝ (Ioi 0) (p ∘ q) := by
    refine ⟨cv.1,?_⟩
    intro x hx y hy a b ha hb e
    exact (cc.2 (inside hx) (inside hy) ha hb e).trans
      (anti (inside (cv.1 hx hy ha hb e)) (cc.1 (inside hx) (inside hy) ha hb e)
        (cv.2 hx hy ha hb e))
  have inc : MonotoneOn (p ∘ q) (Ioi 0) := fun _ hx _ hy h =>
    anti (inside hy) (inside hx) (max_le_max (sub_le_sub_left h 1) le_rfl)
  obtain ⟨P,sf,rep⟩ := represent_profile conc inc (fun _ ht => nn _ (inside ht))
  have slope : P.b = 0 := by
    by_contra hb
    have pb := lt_of_le_of_ne P.slope (Ne.symm hb)
    let t := (p 0+1)/P.b
    have p0 := nn 0 ⟨le_rfl,zero_le_one⟩
    have pt : 0 < t := div_pos (by linarith) pb
    have lo : 0 ≤ ∫ s, min t s ∂P.κ :=
      integral_nonneg_of_ae (P.support.mono fun _ hs => le_min pt.le hs)
    have h := (rep t pt).le.trans (anti ⟨le_rfl,zero_le_one⟩ (inside pt) (inside pt).1)
    have bt : P.b*t = p 0+1 := mul_div_cancel₀ _ hb
    rw [CurvatureProfile.height,bt] at h
    linarith only [h,lo,P.base]
  let r (s : ℝ) := 1-min 1 s
  have hr : Measurable r := by unfold r; fun_prop
  refine ⟨P.m,P.κ.map r,P.base,inferInstance,?_,?_,?_⟩
  · rw [integrable_map_measure (by fun_prop) hr.aemeasurable]
    simpa only [Function.comp_def,r,sub_sub_cancel] using P.moment
  · apply (ae_map_iff hr.aemeasurable measurableSet_Icc).mpr
    exact P.support.mono fun s hs =>
      ⟨sub_nonneg.mpr (min_le_left _ _),sub_le_self _ (le_min zero_le_one hs)⟩
  · intro x hx
    have h := rep (1-x) (sub_pos.mpr hx.2)
    simp only [Function.comp_apply,q,sub_sub_cancel,max_eq_left hx.1,
      CurvatureProfile.height,slope,zero_mul,add_zero] at h
    rw [← h,integral_map hr.aemeasurable (by fun_prop)]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    change (1-x) ⊓ s = 1-(x ⊔ (1-(1 ⊓ s)))
    rw [sub_sup,sub_sub_cancel,← inf_assoc,inf_eq_left.mpr (sub_le_self _ hx.1)]

private theorem profile_masses {ρ : Measure ℝ} {c : ℝ} (hc : 0 ≤ c)
    (repr : ∀ s ∈ Ico (0:ℝ) 1, p s = c + ∫ a, 1-max s a ∂ρ)
    (supp : ∀ᵐ a ∂ρ, a ∈ Icc (0:ℝ) 1) (reg : RegularChord p) :
    0 < ρ (Ico 0 1) ∧ (0 < c ∨ 0 < ρ (Ioo 0 1)) := by
  constructor
  · rw [pos_iff_ne_zero]
    intro h
    apply reg.nonflat
    refine ⟨c,fun s hs => ?_⟩
    rw [repr s hs,add_eq_left]
    apply integral_eq_zero_of_ae
    filter_upwards [supp,measure_eq_zero_iff_ae_notMem.mp h] with a ha hn
    have e : a = 1 := ha.2.eq_or_lt.resolve_right (fun l => hn ⟨ha.1,l⟩)
    simp only [e,max_eq_right hs.2.le,sub_self,Pi.zero_apply]
  · rcases hc.eq_or_lt with ec|cp
    · right
      rw [pos_iff_ne_zero]
      intro h
      apply reg.nontent
      refine ⟨∫ a, 1-a ∂ρ,fun s hs => ?_⟩
      rw [repr s hs,← ec,zero_add,← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [supp,measure_eq_zero_iff_ae_notMem.mp h] with a ha hn
      rcases ha.1.eq_or_lt with e|ap
      · rw [← e,max_eq_left hs.1,sub_zero,one_mul]
      · have e : a = 1 := ha.2.eq_or_lt.resolve_right (fun l => hn ⟨ap,l⟩)
        rw [e,max_eq_right hs.2.le,sub_self,zero_mul]
    · exact Or.inl cp

def profileRay (p : ℝ → ℝ) (t : ℝ) := 2 * ∫ s in Ioc (0:ℝ) 1, cos (t*s) * p s

theorem profile_as_chord {ρ : Measure ℝ} {c : ℝ}
    (repr : ∀ s ∈ Ico (0:ℝ) 1, p s = c + ∫ a, 1-max s a ∂ρ) :
    profileRay p = fun t => (chordRay ρ c t).re := by
  funext t
  simp only [profileRay,chordRay,Complex.ofReal_re]
  rw [← restrict_Ico_eq_restrict_Ioc]
  exact congrArg (fun z : ℝ => 2*z) (setIntegral_congr_fun measurableSet_Ico
    (fun s hs => congrArg (fun x : ℝ => cos (t*s) * x) (repr s hs)))

theorem RegularChord.data (reg : RegularChord p) :
    ∃ (c : ℝ) (ρ : Measure ℝ), 0 ≤ c ∧ SFinite ρ ∧
      Integrable (fun a : ℝ => 1-a) ρ ∧ (∀ᵐ a ∂ρ, a ∈ Icc (0:ℝ) 1) ∧
      0 < ρ (Ico 0 1) ∧ (0 < c ∨ 0 < ρ (Ioo 0 1)) ∧
      profileRay p = (fun t => (chordRay ρ c t).re) := by
  obtain ⟨c,ρ,hc,sf,hi,supp,repr⟩ := decreasing_profile reg.concave reg.decreasing reg.nonneg
  have eq := profile_as_chord repr
  obtain ⟨mass,nt⟩ := profile_masses hc repr supp reg
  exact ⟨c,ρ,hc,sf,hi,supp,mass,nt,eq⟩

theorem RegularChord.sign_data (reg : RegularChord p) :
    (∀ z ∈ Ioc (0:ℝ) π, 0 < profileRay p z) ∧
    StrictMonoOn (fun z => z^2*profileRay p z/(2*sin z)) (Ioo π (2*π)) := by
  obtain ⟨c,ρ,hc,sf,hi,supp,mass,_,eq⟩ := reg.data
  rw [eq]
  refine ⟨fun _ hz => chord_positive hc hi supp mass hz,?_⟩
  have m := add_pos_of_nonneg_of_pos hc (half_pos (chord_moment_pos hi supp mass))
  intro x hx y hy lt
  exact sub_pos.mp ((mul_pos m (sub_pos.mpr lt)).trans_le (chord_secant c hi supp hx hy lt))

theorem RegularChord.first_zero (reg : RegularChord p) :
    ∃ t ∈ Ioo π (2*π), profileRay p t = 0 ∧ deriv (profileRay p) t < 0 ∧
      ∀ u ∈ Ioo (0:ℝ) (2*π), profileRay p u = 0 → u = t := by
  obtain ⟨c,ρ,hc,sf,hi,supp,mass,nt,eq⟩ := reg.data
  obtain ⟨t,ht,zero,d,unique⟩ := first_chord_zero hc hi supp mass nt
  rw [eq]
  exact ⟨t,ht,congrArg Complex.re zero,d,fun u hu e => unique u hu (Complex.ext e (Complex.ofReal_im _))⟩

end Matheron.Corner
