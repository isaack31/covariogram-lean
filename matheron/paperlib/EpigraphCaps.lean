import PairedCuts
import ProfileGraph

/-! A direct two-dimensional formula for a sharp cap. Both coordinates
are divided by the end scale b, giving a Jacobian b². -/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace Matheron.Contact
namespace ChordSides
variable (d : ChordSides)

def region := {z : ℝ × ℝ | z.1 ∈ d.domain ∧ d.graph z.1 ≤ z.2}

theorem measurable_region : MeasurableSet d.region :=
  (d.convex.1.ordConnected.measurableSet.preimage measurable_fst).inter
    (measurableSet_le (d.measurable.comp measurable_fst) measurable_snd)

end ChordSides

namespace Tangential

def box (M : ℝ) := Icc (-M) M ×ˢ Icc (0:ℝ) M

theorem compact_box (M : ℝ) : IsCompact (box M) := isCompact_Icc.prod isCompact_Icc

def gate (t R : ℝ) := {z : ℝ × ℝ | z.2 ≤ R+t*z.1}

theorem measurable_gate (t R : ℝ) : MeasurableSet (gate t R) :=
  measurableSet_le measurable_snd (measurable_const.add (measurable_const.mul measurable_fst))

def wave (b t : ℝ) (z : ℝ × ℝ) : ℂ :=
  b * ((b:ℂ)*Complex.I) * Complex.exp (↑(b*(t*z.1-z.2)) * Complex.I)

theorem norm_wave (b t : ℝ) (z : ℝ × ℝ) : ‖wave b t z‖ = b^2 := by
  rw [wave,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,norm_mul,norm_mul,
    Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,← sq,sq_abs]

private theorem column {b x t R y : ℝ} (hb : 0 < b) (h : y ≤ R+t*x) :
    (∫ r in Icc y (R+t*x), wave b t (x,r)) =
      b * Complex.exp (↑(b*(t*x-y)) * Complex.I) -
      b * Complex.exp (↑(-(b*R)) * Complex.I) := by
  let c : ℂ := -((b:ℂ)*Complex.I)
  have hc : c ≠ 0 := neg_ne_zero.mpr (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr hb.ne') Complex.I_ne_zero)
  let a := Complex.exp (↑(b*(t*x)) * Complex.I)
  have id (r : ℝ) : a * Complex.exp (c*r) = Complex.exp (↑(b*(t*x-r)) * Complex.I) := by
    unfold a c
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have f (r : ℝ) : wave b t (x,r) = b * ((b:ℂ)*Complex.I) * (a * Complex.exp (c*r)) := by
    rw [id]; rfl
  simp_rw [f]
  rw [integral_const_mul,integral_const_mul,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h,integral_exp_mul_complex hc]
  have hi := id (R+t*x)
  rw [show b*(t*x-(R+t*x)) = -(b*R) by ring] at hi
  rw [← id y,← hi,show (b:ℂ)*Complex.I = -c by simp [c]]
  field_simp
  ring

variable {d : ChordSides} {M t T R b : ℝ}

theorem bounded_gate (p : ClosedPhase d.domain d.graph) (T R : ℝ) (hT : 0 ≤ T) :
    ∃ B > 0, ∀ M ≥ B, ∀ t : ℝ, |t| ≤ T → d.region ∩ gate t R ⊆ box M := by
  obtain ⟨B,hB,bd⟩ := p.supported.tilt_bounded T R
  refine ⟨max B (R+T*B),hB.trans_le (le_max_left _ _),fun M hm t ht z hz => ?_⟩
  have sub : z.1 ∈ Icc (-B) B := bd t ht
    ⟨hz.1.1,sub_le_iff_le_add.mpr (hz.1.2.trans hz.2)⟩
  have l := le_trans (le_max_left _ _) hm
  have x := abs_le.mpr sub
  have g : t*z.1 ≤ T*B := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul ht x (abs_nonneg _) hT)
  exact ⟨abs_le.mp (x.trans l),(d.nonneg _).trans hz.1.2,
    (show z.2 ≤ R+t*z.1 from hz.2).trans
      ((add_le_add le_rfl g).trans ((le_max_right _ _).trans hm))⟩

theorem epigraph_integral (p : ClosedPhase d.domain d.graph) (hb : 0 < b)
    (sub : d.region ∩ gate t R ⊆ box M) :
    (∫ z in box M ∩ gate t R, d.region.indicator (wave b t) z) =
      sharpWave d.domain d.graph b t R := by
  let S := d.region ∩ gate t R
  let J := tiltCut d.domain d.graph t R
  let a (x : ℝ) := Complex.exp (↑(b*(t*x-d.graph x)) * Complex.I)
  let c := Complex.exp (↑(-(b*R)) * Complex.I)
  have ms : MeasurableSet S := d.measurable_region.inter (measurable_gate t R)
  have k : IsCompact J := p.supported.tilt_compact p.supported_closed t R
  have i : IntegrableOn a J := by
    apply (integrableOn_const (C := (1:ℝ)) k.measure_lt_top.ne).mono'
    · exact (((Complex.continuous_ofReal.measurable.comp
        (measurable_const.mul ((measurable_const.mul measurable_id).sub d.measurable))).mul
        measurable_const).cexp).aestronglyMeasurable
    exact Eventually.of_forall fun x => (Complex.norm_exp_ofReal_mul_I _).le
  have e : box M ∩ gate t R ∩ d.region = S := by
    rw [inter_assoc,inter_comm (gate t R),inter_eq_right.mpr sub]
  have cw : Continuous (wave b t) := by unfold wave; fun_prop
  have int : Integrable (S.indicator (wave b t)) ((volume : Measure ℝ).prod volume) :=
    (integrable_indicator_iff ms).mpr ((cw.continuousOn.integrableOn_compact (compact_box M)).mono_set sub)
  have formula : sharpWave d.domain d.graph b t R = ∫ x in J, ((b:ℂ)*a x - b*c) := by
    rw [integral_sub (i.const_mul _) (integrableOn_const k.measure_lt_top.ne),
      integral_const_mul,setIntegral_const,Complex.real_smul]
    change (b:ℂ) * (∫ x in J, a x) - b * (volume.real J : ℂ) * c = _
    ring
  rw [setIntegral_indicator d.measurable_region,e,formula,Measure.volume_eq_prod,
    ← integral_indicator ms,integral_prod _ int,← integral_indicator k.measurableSet]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ J
  · have eq : (fun r : ℝ => S.indicator (wave b t) (x,r)) =
        (Icc (d.graph x) (R+t*x)).indicator (fun r => wave b t (x,r)) := by
      ext1 r
      simp only [S,ChordSides.region,gate,indicator,mem_inter_iff,mem_ofPred_eq,hx.1,true_and,mem_Icc]
    rw [eq,indicator_of_mem hx,integral_indicator measurableSet_Icc]
    exact column hb (sub_le_iff_le_add.mp hx.2)
  have no (r : ℝ) : (x,r) ∉ S := fun h =>
    hx ⟨h.1.1,sub_le_iff_le_add.mpr (h.1.2.trans h.2)⟩
  rw [indicator_of_notMem hx]
  simp [no]

end Tangential
end Matheron.Contact
