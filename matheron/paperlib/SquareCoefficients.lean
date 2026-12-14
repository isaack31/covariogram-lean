import SquareProfile
import SquareModes

open Set MeasureTheory Filter
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Fibre.Square
open Modes (Base Triple Regular)
variable {C : Set Base}

private theorem length {B : Set ℝ} (k : IsCompact B) (v : Convex ℝ B) (n : B.Nonempty) :
    moment 0 (B + unitSegment) = moment 0 B + 2 := by
  have b := csInf_le_csSup n k.bddBelow k.bddAbove
  have j := eq_Icc_csInf_csSup_of_connected_bdd_closed ⟨n,v.isPreconnected⟩
    k.bddBelow k.bddAbove k.isClosed
  rw [j,unitSegment,Icc_add_Icc b (by norm_num)]
  simp only [moment,zero_mul,Complex.exp_zero,setIntegral_const,Real.volume_real_Icc_of_le b,
    Real.volume_real_Icc_of_le (show sInf B + -1 ≤ sSup B + 1 by linarith),Complex.real_smul]
  push_cast
  ring

private theorem expand_zero (k : IsCompact C) (v : Convex ℝ C) :
    diag (C + vertical 1) 0 = diag C 0 + 2 * moment 0 (Prod.fst '' C) := by
  have kc : IsCompact (C + vertical 1) := k.add (isCompact_singleton.prod (isCompact_Icc (a := (-1:ℝ)) (b := 1)))
  have kd := k.image continuous_fst
  have i : Integrable ((Prod.fst '' C).indicator (fun _ => (2 : ℂ))) :=
    (integrable_indicator_iff kd.measurableSet).mpr (integrableOn_const kd.measure_lt_top.ne)
  have f (x : ℝ) : weight (C + vertical 1) 0 0 x =
      weight C 0 0 x + (Prod.fst '' C).indicator (fun _ => (2 : ℂ)) x := by
    simp only [weight,zero_apply,Complex.exp_zero,one_mul,section_add]
    by_cases h : x ∈ Prod.fst '' C
    · obtain ⟨⟨a,b⟩,m,e⟩ := h
      change a = x at e
      subst a
      rw [indicator_of_mem (show x ∈ Prod.fst '' C from ⟨_,m,rfl⟩)]
      exact length (slice_compact k x) (slice_convex v x) ⟨b,m⟩
    · have e : slice C x = ∅ := eq_empty_of_forall_notMem fun y hy => h ⟨(x,y),hy,rfl⟩
      simp [e,h,moment]
  change Z (C + vertical 1) ((0 : ℂ) • Complex.ofRealCLM) 0 = Z C ((0 : ℂ) • Complex.ofRealCLM) 0 + _
  have e : (0 : ℂ) • Complex.ofRealCLM = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    simp [smul_apply]
  rw [e,(separate kc 0 0).2,(separate k 0 0).2]
  simp_rw [f]
  rw [integral_add (separate k 0 0).1 i,integral_indicator kd.measurableSet]
  simp only [moment,zero_mul,Complex.exp_zero,← integral_const_mul,mul_one]

private theorem mixed (k : IsCompact C) (v : Convex ℝ C) (n : C.Nonempty) :
    diag C 0 - (diag (C + horizontal 1) 0 + diag (C + vertical 1) 0) +
      diag (C + vertical 1 + horizontal 1) 0 = 4 := by
  have e : Prod.fst '' (C + horizontal 1) = Prod.fst '' C + unitSegment := by
    ext x
    constructor
    · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
      exact ⟨_,⟨_,ha,rfl⟩,_,hb.1,rfl⟩
    · rintro ⟨_,⟨a,ha,rfl⟩,b,hb,rfl⟩
      exact ⟨_,⟨a,ha,(b,0),⟨hb,rfl⟩,rfl⟩,rfl⟩
  have col := expand_zero (C := C + horizontal 1) (k.add (isCompact_Icc.prod isCompact_singleton))
    (v.add ((convex_Icc _ _).prod (convex_singleton _)))
  have cv : Convex ℝ (Prod.fst '' C) := v.linear_image (LinearMap.fst ℝ ℝ ℝ)
  rw [add_right_comm C (vertical 1),col,e,length (k.image continuous_fst) cv (n.image _),
    expand_zero k v]
  ring

theorem at_zero (k : IsCompact C) (v : Convex ℝ C) (n : C.Nonempty) :
    numerators C 0 = (4,-8,4) := by
  have e := mixed k v n
  simp only [numerators,neg_zero,Complex.exp_zero,one_pow,one_mul]
  exact Prod.ext e (Prod.ext (by linear_combination -2 * e) e)

private theorem diag_continuous (k : IsCompact C) : Continuous (diag C) := by
  unfold diag Z
  apply continuous_parametric_integral_of_continuous _ k
  simp only [smul_apply,Complex.ofRealCLM_apply,smul_eq_mul]
  fun_prop

theorem active (k : IsCompact C) (v : Convex ℝ C) (n : C.Nonempty) :
    ∃ z : ℂ, 0 < z.re ∧ ∀ᶠ t in 𝓝 z, 0 < t.re ∧ Regular (coefficients C t) := by
  have h : IsCompact (horizontal 1) := isCompact_Icc.prod isCompact_singleton
  have y : IsCompact (vertical 1) := isCompact_singleton.prod isCompact_Icc
  have a := diag_continuous k
  have b := diag_continuous (k.add h)
  have c := diag_continuous (k.add y)
  have d := diag_continuous ((k.add y).add h)
  have cont : Continuous (numerators C) := by unfold numerators; fun_prop
  have op : IsOpen {t : ℂ | Regular (numerators C t)} :=
    (isOpen_ne_fun cont.fst continuous_const).inter
      ((isOpen_ne_fun cont.snd.fst continuous_const).inter (isOpen_ne_fun cont.snd.snd continuous_const))
  obtain ⟨r,hr,ball⟩ := Metric.isOpen_iff.mp op 0 (by
    change Regular (numerators C 0)
    simp only [at_zero k v n,Regular]
    norm_num)
  let z : ℂ := ↑(r/2)
  have hz : 0 < z.re := by simp [z,hr]
  have zmem : z ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball,dist_zero_right,show z = ↑(r/2) by rfl,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith
  refine ⟨z,hz,?_⟩
  filter_upwards [Metric.isOpen_ball.eventually_mem zmem,
    (isOpen_lt (continuous_const (y := (0:ℝ))) Complex.continuous_re).eventually_mem hz] with t m ht
  change 0 < t.re at ht
  have nt : t ≠ 0 := fun eq => by simp [eq] at ht
  have xt : Complex.exp t ≠ Complex.exp (-t) := by
    intro e
    have q := congrArg (fun w : ℂ => ‖w‖) e
    simp only [Complex.norm_exp,Complex.neg_re,Real.exp_eq_exp] at q
    linarith
  have r := show Regular (numerators C t) from ball m
  have p := div_ne_zero (pow_ne_zero 2 nt) (pow_ne_zero 2 (sub_ne_zero.mpr xt))
  exact ⟨ht,mul_ne_zero p r.1,mul_ne_zero p r.2.1,mul_ne_zero p r.2.2⟩

end Matheron.Fibre.Square
