import FaceDepth
import FaceDecay

/-! Push the transverse volume forward by the depth of a chord endpoint.
The minimum face is the only possible singular contribution. -/
open Set MeasureTheory Filter
open scoped ENNReal Pointwise Topology
noncomputable section
namespace Matheron.Contact.Facet
section
variable {Y : Type}

variable {S : Set (ℝ × Y)} {D : Set Y} {a : Y → ℝ} {h : ℝ}

/-- The sign distinguishes upper and lower endpoints. -/
structure EndAt (S : Set (ℝ × Y)) (D : Set Y) (a : Y → ℝ) (h s : ℝ) : Prop where
  sign : s = 1 ∨ s = -1
  proj : D = Prod.snd '' S
  base : ∃ p, (h,p) ∈ S
  order : ∀ t y, (t,y) ∈ S → 0 ≤ s*(t-h)
  mem : ∀ y ∈ D, (a y,y) ∈ S
  best : ∀ t y, (t,y) ∈ S → s*(a y-h) ≤ s*(t-h)
  outside : ∀ y ∉ D, a y = 0

variable {s : ℝ}

private theorem cap_image (A : EndAt S D a h s) (b : ℝ) :
    cap D (fun y => s*(a y-h)) b =
      Prod.snd '' (S ∩ {p | s*(p.1-h) ≤ b}) := by
  ext y
  constructor
  · exact fun hy => ⟨(a y,y),⟨A.mem _ hy.2,hy.1⟩,rfl⟩
  rintro ⟨⟨t,y⟩,⟨ht,hb⟩,rfl⟩
  exact ⟨(A.best t y ht).trans hb, A.proj.symm ▸ (show y ∈ Prod.snd '' S from ⟨(t,y),ht,rfl⟩)⟩

section
variable [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

private theorem depth_meas (A : EndAt S D a h s) (k : IsCompact S) :
    Measurable (fun y => s*(a y-h)) := by
  apply measurable_of_Iic
  intro b
  have kd : IsCompact D := A.proj.symm ▸ k.image continuous_snd
  have m : MeasurableSet (cap D (fun y => s*(a y-h)) b) := by
    rw [cap_image A]
    exact ((k.inter_right (isClosed_le (by fun_prop) continuous_const)).image
      continuous_snd).measurableSet
  by_cases hb : s*(0-h) ≤ b
  · convert m.union kd.measurableSet.compl using 1
    ext y
    by_cases hy : y ∈ D
    · simp [cap,hy]
    simp only [cap,mem_preimage,mem_Iic,A.outside y hy, hb,mem_union,mem_inter_iff,
      mem_compl_iff,hy,not_false_eq_true,or_true]
  convert m using 1
  ext y
  by_cases hy : y ∈ D
  · simp [cap,hy]
  simp only [cap,mem_preimage,mem_Iic,A.outside y hy,hb,mem_inter_iff,hy,and_false]

theorem EndAt.meas (A : EndAt S D a h s) (k : IsCompact S) : Measurable a := by
  have e : a = fun y => s * (s*(a y-h)) + h := by
    funext y
    rcases A.sign with rfl | rfl <;> ring
  exact e.symm ▸ (show Measurable (fun y => s * (s*(a y-h)) + h) from
    (measurable_const.mul (depth_meas A k)).add measurable_const)

end

variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

theorem EndAt.ac (A : EndAt S D a h s) (k : IsCompact S) (cv : Convex ℝ S) (H : ℝ) :
    (volume.restrict (D \ {y | (h,y) ∈ S})).map (fun y => a y - H) ≪ volume := by
  let d (y : Y) := s*(a y-h)
  have kd : IsCompact D := A.proj.symm ▸ k.image continuous_snd
  have md : Measurable d := depth_meas A k
  have shr : ∃ p : Y, ∀ b : ℝ, 0 < b → ∀ r ∈ Icc (0:ℝ) 1,
      ((1-r) • p) +ᵥ (r • cap D d b) ⊆ cap D d (r*b) := by
    obtain ⟨p,hp⟩ := A.base
    refine ⟨p,fun b _ r hr => ?_⟩
    unfold d
    rw [cap_image A,cap_image A]
    rintro _ ⟨_,⟨_,⟨⟨t,y⟩,⟨ht,hb⟩,rfl⟩,rfl⟩,rfl⟩
    refine ⟨_,⟨cv hp ht (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel _ _),?_⟩,rfl⟩
    change s*((1-r)*h+r*t-h) ≤ r*b
    change s*(t-h) ≤ b at hb
    convert mul_le_mul_of_nonneg_left hb hr.1 using 1
    ring
  have ac := depth_ac kd d md shr
  have off : d ⁻¹' Ioi 0 ∩ D = D \ {y | (h,y) ∈ S} := by
    ext y
    constructor
    · rintro ⟨hy,hD⟩
      change 0 < s*(a y-h) at hy
      exact ⟨hD,fun e => hy.not_ge (by simpa using A.best h y e)⟩
    rintro ⟨hD,e⟩
    refine ⟨lt_of_le_of_ne (A.order _ _ (A.mem y hD)) ?_,hD⟩
    intro eq
    have q : a y = h := sub_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_left (by
      rcases A.sign with rfl | rfl <;> norm_num))
    exact e (q ▸ A.mem y hD)
  rw [Measure.restrict_map md measurableSet_Ioi,Measure.restrict_restrict (md measurableSet_Ioi),
    off] at ac
  let f (t : ℝ) := s*t + (h-H)
  have mp : MeasurePreserving f volume volume := by
    have l : MeasurePreserving (fun t : ℝ => s*t) volume volume := by
      refine ⟨by fun_prop,?_⟩
      rcases A.sign with rfl | rfl
      · simp
      simp only [neg_one_mul]
      exact Measure.map_neg_eq_self volume
    exact l.add_right volume (h-H)
  have q := ac.map mp.measurable
  rw [mp.map_eq,Measure.map_map mp.measurable md] at q
  have eq : f ∘ d = fun y => a y - H := by
    funext y
    simp only [Function.comp_apply,f,d]
    rcases A.sign with rfl | rfl <;> ring
  rwa [eq] at q

end

local notation "Y" => EuclideanSpace ℝ (Fin 5)
variable {S : Set (ℝ × Y)} {D : Set Y} {a : Y → ℝ} {h H s : ℝ} {z : ℕ → ℂ}

def value (H : ℝ) (z : ℂ) (t : ℝ) := Complex.exp (z * ((t-H : ℝ) : ℂ))

def mass (w : Y → ℝ) (F : Set Y) : ℝ := ∫ y in F, w y

variable {w : Y → ℝ}

theorem end_int (A : EndAt S D a h s) (k : IsCompact S)
    (bound : ∀ t y, (t,y) ∈ S → t ≤ H) (cw : Continuous w)
    (pos : ∀ y, 0 ≤ w y) {u : ℂ} (hu : 0 ≤ u.re) :
    IntegrableOn (fun y => (w y : ℂ) * value H u (a y)) D := by
  have kd : IsCompact D := A.proj.symm ▸ k.image continuous_snd
  have ma := A.meas k
  apply (cw.continuousOn.integrableOn_compact kd).mono'
    (by unfold value; fun_prop)
  filter_upwards [ae_restrict_mem kd.measurableSet] with y hy
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pos y)]
  apply mul_le_of_le_one_right (pos y)
  unfold value
  rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonneg_of_nonpos hu (sub_nonpos.mpr (bound _ _ (A.mem _ hy)))

theorem end_limit (A : EndAt S D a h s) (k : IsCompact S) (cv : Convex ℝ S)
    (bound : ∀ t y, (t,y) ∈ S → t ≤ H) (cw : Continuous w)
    (pos : ∀ y, 0 ≤ w y) (reg : Regular z) :
    Tendsto (fun j => (∫ y in D, (w y : ℂ) * value H (z j) (a y)) -
      (mass w {y | (h,y) ∈ S} : ℂ) * value H (z j) h) atTop (𝓝 0) := by
  let F : Set Y := {y | (h,y) ∈ S}
  let f (y : Y) := a y - H
  have mf : Measurable f := (A.meas k).sub measurable_const
  have mF : MeasurableSet F := k.measurableSet.preimage
    (measurable_const.prodMk measurable_id)
  have kd : IsCompact D := A.proj.symm ▸ k.image continuous_snd
  have sub : F ⊆ D := fun y hy => A.proj.symm ▸
    (show y ∈ Prod.snd '' S from ⟨(h,y),hy,rfl⟩)
  let μ := (volume : Measure Y).restrict (D \ F)
  let ρ := fun y => ENNReal.ofReal (w y)
  let ν := μ.withDensity ρ
  have iw : Integrable w μ := (cw.continuousOn.integrableOn_compact kd).mono_set sdiff_subset
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity iw.lintegral_lt_top.ne
  have ac : ν.map f ≪ volume :=
    ((withDensity_absolutelyContinuous μ ρ).map mf).trans (A.ac k cv H)
  have le : ∀ᵐ x ∂ν.map f, x ≤ 0 := by
    rw [ae_map_iff mf.aemeasurable measurableSet_Iic]
    apply (withDensity_absolutelyContinuous μ ρ).ae_le
    filter_upwards [ae_restrict_mem (kd.measurableSet.inter mF.compl)] with y hy
    exact sub_nonpos.mpr (bound _ _ (A.mem _ hy.1))
  refine (decay ac le reg).congr fun j => ?_
  rw [integral_map mf.aemeasurable (by fun_prop)]
  unfold ν ρ
  rw [integral_withDensity_eq_integral_toReal_smul cw.measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (pos _),Complex.real_smul]
  change (∫ y in D \ F, (w y : ℂ) * value H (z j) (a y)) = _
  rw [setIntegral_sdiff mF (end_int A k bound cw pos (reg.1 j)) sub]
  congr 1
  unfold mass
  rw [← integral_complex_ofReal,← integral_mul_const]
  apply setIntegral_congr_fun mF
  intro y hy
  have e := le_antisymm (A.best h y hy) (by simpa using A.order _ _ (A.mem y (sub hy)))
  have ah : a y = h := by rcases A.sign with rfl | rfl <;> linarith
  exact congrArg (fun t => (w y : ℂ) * value H (z j) t) ah

end Matheron.Contact.Facet
