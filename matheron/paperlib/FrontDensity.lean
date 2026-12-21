import FrontMeans
import CapEstimate
import CapRatio

/-! A density theorem in ordinary planar caps suffices for tilted means.
The cap density input is needed separately for each rational level. -/
open Set MeasureTheory Filter Matheron.Surface Matheron.Boundary
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Matheron.Contact.Facet
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "Frame" => (E ≃L[ℝ] (X × Y))
variable {D F : Set X} {hd : Body D} {n p : X}

def CapDensity (hd : Body D) (n : X) (F : Set X) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ),
    volume.real (Caps.cap hd n t \ F) ≤ ε * volume.real (Caps.cap hd n t)

private theorem kernel_mass (hd : Body D) (n : X) (s : ℝ) :
    0 < ∫ x in D, Caps.kernel hd n s x := by
  have e (x : X) : Caps.kernel hd n s x =
      Real.exp (-s * hd.support 0 n) * Real.exp ⟪s • n,x⟫ := by
    rw [Caps.kernel,Caps.depth,real_inner_smul_left,← Real.exp_add]
    congr 1
    ring
  simp_rw [e]
  rw [integral_const_mul]
  exact mul_pos (Real.exp_pos _) (hd.laplace_pos _)

private theorem kernel_mean (hd : Body D) (n : X) (f : X → ℝ) (s : ℝ) :
    tiltedMean D n f s =
      (∫ x in D, Caps.kernel hd n s x * f x) / (∫ x in D, Caps.kernel hd n s x) := by
  have e (x : X) : Caps.kernel hd n s x =
      Real.exp (-s * hd.support 0 n) * Real.exp ⟪s • n,x⟫ := by
    rw [Caps.kernel,Caps.depth,real_inner_smul_left,← Real.exp_add]
    congr 1
    ring
  simp_rw [e,mul_assoc]
  rw [integral_const_mul,integral_const_mul,mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rfl

private theorem cap_volume_le (hd : Body D) (n : X) {s t : ℝ} (hs : 0 ≤ s) :
    volume.real (Caps.cap hd n t) ≤
      Real.exp (s*t) * ∫ x in D, Caps.kernel hd n s x := by
  have i (v : X) : IntegrableOn (fun x => Tilt v x * (1:ℝ)) D :=
    (show Continuous (fun x => Tilt v x * (1:ℝ)) by unfold Tilt; fun_prop).continuousOn.integrableOn_compact
      hd.compact
  have h := Caps.localize hd (f := fun _ => (1:ℝ)) (fun _ => zero_le_one) i
    (C := 1) (fun v => by simp [laplace,Tilt]) n (t := t) hs
  rwa [setIntegral_const,smul_eq_mul,mul_one,one_mul] at h

/-- In the depth band [0,2A/s] use the area of its missing part.
Beyond that band the s/2 kernel dominates at cost exp(-A). -/
theorem CapDensity.tilted_compl (dense : CapDensity hd n F) (mF : MeasurableSet F) :
    Tendsto (tiltedMean D n (Fᶜ.indicator (fun _ => (1:ℝ)))) atTop (𝓝 0) := by
  let g := Fᶜ.indicator (fun _ => (1:ℝ))
  have ig : IntegrableOn g D := (integrableOn_const hd.compact.measure_lt_top.ne).indicator mF.compl
  have nn (x : X) (_ : x ∈ D) : 0 ≤ g x := indicator_nonneg (fun _ _ => zero_le_one) _
  apply tendsto_order.mpr
  constructor
  · intro l hl
    exact Eventually.of_forall fun s => hl.trans_le (tilted_mono_const hd n ig nn s)
  intro ε he
  have lim : Tendsto (fun a : ℝ => Real.exp (-a) * 4) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (4:ℝ)
  obtain ⟨A,pA,hA⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (lim.eventually (gt_mem_nhds (half_pos he)))).exists
  let δ := (ε/2)/Real.exp (2*A)
  have pd : 0 < δ := div_pos (half_pos he) (Real.exp_pos _)
  have sc : Tendsto (fun s : ℝ => 2*A/s) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,(eventually_gt_atTop (0:ℝ)).mono fun s hs => show 0 < 2*A/s by positivity⟩
    simpa only [div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (2*A)
  filter_upwards [eventually_gt_atTop (0:ℝ),sc.eventually (dense δ pd)] with s hs h
  let t := 2*A/s
  have st : s*t = 2*A := by unfold t; field_simp
  let B := Caps.cap hd n t \ F
  have mB : MeasurableSet B := (Caps.compact hd n t).measurableSet.diff mF
  have sub : B ⊆ D := fun _ hx => hx.1.1
  let k := Caps.kernel hd n
  have ik (r : ℝ) : IntegrableOn (k r) D :=
    (Caps.continuous hd n r).continuousOn.integrableOn_compact hd.compact
  let Z := ∫ x in D, k s x
  have pZ : 0 < Z := kernel_mass hd n s
  have inside : volume.real B ≤ ε/2 * Z := by
    have cmp := cap_volume_le hd n (t := t) hs.le
    rw [st] at cmp
    refine le_trans h ((mul_le_mul_of_nonneg_left cmp pd.le).trans_eq ?_)
    rw [← mul_assoc,show δ * Real.exp (2*A) = ε/2 from div_mul_cancel₀ _ (Real.exp_pos _).ne']
  have dbl : (∫ x in D, k (s/2) x) ≤ 4 * Z := by
    have d := Caps.doubling hd n (s/2)
    rw [show 2*(s/2) = s by ring,finrank_euclideanSpace_fin] at d
    norm_num at d
    exact d
  have outside : Real.exp (-A) * (∫ x in D, k (s/2) x) < ε/2 * Z := by
    refine (mul_le_mul_of_nonneg_left dbl (Real.exp_pos _).le).trans_lt ?_
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right hA pZ
  have bi : IntegrableOn (B.indicator (fun _ => (1:ℝ))) D :=
    (integrableOn_const hd.compact.measure_lt_top.ne).indicator mB
  have cmp : (∫ x in D, k s x * g x) ≤
      (∫ x in D, B.indicator (fun _ => (1:ℝ)) x) +
        Real.exp (-A) * (∫ x in D, k (s/2) x) := by
    rw [← integral_const_mul,← integral_add bi ((ik _).const_mul _)]
    refine setIntegral_mono_on (ig.continuousOn_mul (Caps.continuous hd n s).continuousOn hd.compact)
      (bi.add ((ik _).const_mul _)) hd.compact.measurableSet ?_
    intro x hx
    change k s x * g x ≤ B.indicator (fun _ => (1:ℝ)) x + Real.exp (-A) * k (s/2) x
    by_cases xf : x ∈ F
    · have xb : x ∉ B := fun a => a.2 xf
      rw [show g x = 0 from indicator_of_notMem (notMem_compl_iff.mpr xf) _,
        indicator_of_notMem xb,mul_zero,zero_add]
      exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    rw [show g x = 1 from indicator_of_mem (show x ∈ Fᶜ from xf) _,mul_one]
    by_cases xb : x ∈ B
    · rw [indicator_of_mem xb]
      exact le_add_of_le_of_nonneg (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) (Caps.depth_nonneg hd n hx)))
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    rw [indicator_of_notMem xb,zero_add]
    have far : t < Caps.depth hd n x := lt_of_not_ge (fun d => xb ⟨⟨hx,d⟩,xf⟩)
    change Real.exp (-s * Caps.depth hd n x) ≤
      Real.exp (-A) * Real.exp (-(s/2) * Caps.depth hd n x)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [st,mul_le_mul_of_nonneg_left far.le hs.le])
  rw [setIntegral_indicator mB,inter_eq_self_of_subset_right sub,setIntegral_const,
    smul_eq_mul,mul_one] at cmp
  change tiltedMean D n g s < ε
  rw [kernel_mean hd,div_lt_iff₀ pZ]
  exact cmp.trans_lt ((add_lt_add_of_le_of_lt inside outside).trans_eq (by ring))

variable {J : Set (X × Y)}

/-- Only countably many levels are needed, each taken strictly below
the volume at the unique exposed point. -/
theorem volume_mean_of_capDensity (k : IsCompact J) (hd : Body (Prod.fst '' J))
    (face : ∀ x ∈ Prod.fst '' J, ⟪n,x⟫ = hd.support 0 n → x = p)
    (dense : ∀ b : ℚ, (b:ℝ) < fibreVolume J p → CapDensity hd n (volumeLevel J b)) :
    Tendsto (tiltedMean (Prod.fst '' J) n (fibreVolume J)) atTop (𝓝 (fibreVolume J p)) := by
  let D := Prod.fst '' J
  let f := fibreVolume J
  have i : IntegrableOn f D := (fibreVolume_bounds k).1
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨b,lb,bp⟩ := exists_rat_btwn hl
    let F := volumeLevel J b
    let g := Fᶜ.indicator (fun _ => (1:ℝ))
    have mF : MeasurableSet F := (volumeLevel_compact k _).measurableSet
    have ig : IntegrableOn g D := (integrableOn_const hd.compact.measure_lt_top.ne).indicator mF.compl
    have zero := (dense b bp).tilted_compl mF
    have lim : Tendsto (fun s => (b:ℝ) - (b:ℝ) * tiltedMean D n g s) atTop (𝓝 (b:ℝ)) := by
      simpa only [mul_zero,sub_zero] using
        (tendsto_const_nhds (x := (b:ℝ))).sub (zero.const_mul (b:ℝ))
    filter_upwards [lim.eventually (lt_mem_nhds lb)] with s hs
    apply hs.trans_le
    change (b:ℝ) - (b:ℝ) * tiltedMean D n g s ≤ tiltedMean D n f s
    let w (x : X) := Real.exp ⟪s • n,x⟫
    have cw : Continuous w := Real.continuous_exp.comp (innerSL ℝ (s • n)).continuous
    have iw : IntegrableOn w D := cw.continuousOn.integrableOn_compact hd.compact
    have wf := i.continuousOn_mul cw.continuousOn hd.compact
    have wg := ig.continuousOn_mul cw.continuousOn hd.compact
    rw [sub_le_iff_le_add,tiltedMean,tiltedMean,← mul_div_assoc,← add_div,
      le_div_iff₀ (hd.laplace_pos _),laplace,← integral_const_mul,← integral_const_mul,
      ← integral_add wf (wg.const_mul _)]
    refine setIntegral_mono_on (iw.const_mul _) (wf.add (wg.const_mul _)) hd.compact.measurableSet ?_
    intro x hx
    change (b:ℝ)*w x ≤ w x*f x + (b:ℝ)*(w x*g x)
    have wp : 0 ≤ w x := (Real.exp_pos _).le
    by_cases xf : x ∈ F
    · rw [show g x = 0 from indicator_of_notMem (notMem_compl_iff.mpr xf) _,
        mul_zero,mul_zero,add_zero,mul_comm (b:ℝ)]
      exact mul_le_mul_of_nonneg_left xf.2 wp
    rw [show g x = 1 from indicator_of_mem (show x ∈ Fᶜ from xf) _,mul_one]
    exact le_add_of_nonneg_left (mul_nonneg wp measureReal_nonneg)
  intro r hr
  let H (x : X) := max (f p) (f x)
  have ic : IntegrableOn (fun _ : X => f p) D := integrableOn_const hd.compact.measure_lt_top.ne
  have ih : IntegrableOn H D := Integrable.sup ic i
  have lim : Tendsto (tiltedMean D n H) atTop (𝓝 (f p)) := by
    refine tilted_face_limit hd n ih (fun _ _ => le_max_left _ _) ?_ ?_
    · intro b hb
      have eq : {x | x ∈ D ∧ b ≤ H x} = volumeLevel J b := by
        ext x
        simp only [H,volumeLevel,mem_ofPred_eq,le_max_iff,not_le.mpr hb,false_or,D,f]
      rw [eq]
      exact volumeLevel_compact k _
    intro x hx ex
    rw [face x hx ex]
    exact max_le le_rfl le_rfl
  filter_upwards [lim.eventually (gt_mem_nhds hr)] with s hs
  have cmp := tilt_order hd i ih (a := 1) (b := 1)
    (fun x _ => mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_one) n s
  rw [one_mul,one_mul] at cmp
  exact cmp.trans_lt hs

end Matheron.Contact.Facet
