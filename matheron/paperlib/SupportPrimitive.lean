import SupportContact
import Mathlib.Analysis.LocallyConvex.Separation

/-! The truncated support integral is a minimum over a compact interval
of slopes. Separation supplies slopes arbitrarily close to the roof,
including above the two extreme abscissae. -/
open Set MeasureTheory Filter
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Profile
local notation "P" => ℝ × ℝ
variable {K : Set P} {R : ℝ}

private theorem hinge_cut {s t x m : ℝ} (ne : t ≠ m) (dir : (m-t)*(x-s) ≤ 0)
    {D : ℝ → ℝ} (val : D t = x-s) :
    hinge s t x = (Iio 0).indicator D t - (Iio m).indicator D t := by
  rcases lt_or_gt_of_ne ne with h|h
  · have le : x ≤ s := le_of_not_gt fun bad =>
      dir.not_gt (mul_pos (sub_pos.mpr h) (sub_pos.mpr bad))
    rw [indicator_of_mem (show t ∈ Iio m from h)]
    rcases lt_or_ge t 0 with neg|pos
    · rw [indicator_of_mem (show t ∈ Iio 0 from neg),sub_self,
        hinge,ite_eq_right (not_le.mpr neg),max_eq_left (sub_nonpos.mpr le)]
    rw [indicator_of_notMem (show t ∉ Iio 0 from not_lt.mpr pos),
      hinge,ite_eq_left pos,max_eq_right (sub_nonneg.mpr le),val]
    ring
  have le : s ≤ x := le_of_not_gt fun bad =>
    dir.not_gt (mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr bad))
  rw [indicator_of_notMem (show t ∉ Iio m from not_lt.mpr h.le),sub_zero]
  rcases lt_or_ge t 0 with neg|pos
  · rw [indicator_of_mem (show t ∈ Iio 0 from neg),
      hinge,ite_eq_right (not_le.mpr neg),max_eq_right (sub_nonneg.mpr le),val]
  rw [indicator_of_notMem (show t ∉ Iio 0 from not_lt.mpr pos),
    hinge,ite_eq_left pos,max_eq_left (sub_nonpos.mpr le)]

theorem Width.trunc_min (k : Width K R) (s : ℝ) {N : ℝ} (hn : 0 ≤ N) :
    ∃ m ∈ Icc (-N) N, trunc K N s = supAt K m - m*s ∧
      ∀ t ∈ Icc (-N) N, supAt K m - m*s ≤ supAt K t - t*s := by
  let F (t : ℝ) := supAt K t - t*s
  have cf : Continuous F := k.cont_supAt.sub (continuous_id.mul continuous_const)
  have zero : (0 : ℝ) ∈ Icc (-N) N := ⟨neg_nonpos.mpr hn,hn⟩
  obtain ⟨m,hm,low⟩ := isCompact_Icc.exists_isMinOn ⟨0,zero⟩ cf.continuousOn
  refine ⟨m,hm,?_,fun _ ht => low ht⟩
  let D (t : ℝ) := absc K t - s
  have ia (x y : ℝ) : IntegrableOn (absc K) (Icc x y) :=
    (k.mono.monotoneOn _).integrableOn_isCompact isCompact_Icc
  have ic (x y : ℝ) : IntegrableOn (fun _ : ℝ => s) (Icc x y) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have integrable : IntegrableOn D (Icc (-N) N) := (ia _ _).sub (ic _ _)
  have cut (x : ℝ) (hx : x ∈ Icc (-N) N) :
      (∫ t in Icc (-N) N, (Iio x).indicator D t) =
        supAt K x - supAt K (-N) - (x - -N)*s := by
    have inter : Icc (-N) N ∩ Iio x = Ico (-N) x := by
      ext t
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le.trans hx.2⟩,h.2⟩⟩
    rw [setIntegral_indicator measurableSet_Iio,inter,← integral_Icc_eq_integral_Ico]
    unfold D
    rw [integral_sub (ia _ _) (ic _ _),k.primitive hx.1,setIntegral_const,
      smul_eq_mul,Real.volume_real_Icc_of_le hx.1]
  have law : (∫ t in Icc (-N) N, hinge s t (absc K t)) =
      ∫ t in Icc (-N) N, (Iio 0).indicator D t - (Iio m).indicator D t := by
    apply integral_congr_ae
    have ne : ∀ᵐ t : ℝ ∂volume, t ≠ m := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae ne] with t ht nt
    have bound : supAt K m - m*s ≤ supAt K t - t*s := low ht
    exact hinge_cut nt (by linarith only [bound,k.tangent t m]) (show D t = absc K t-s from rfl)
  rw [trunc,law,integral_sub (integrable.indicator measurableSet_Iio)
    (integrable.indicator measurableSet_Iio),cut 0 zero,cut m hm]
  ring

theorem Width.trunc_ge (k : Width K R) {s : ℝ} (hs : s ∈ Icc (-R) R) (N : ℝ) :
    roof K s ≤ trunc K N s := by
  rcases le_or_gt 0 N with hn|hn
  · obtain ⟨m,_,eq,_⟩ := k.trunc_min s hn
    rw [eq]
    have h : m*s + roof K s ≤ supAt K m := k.le_sup m (k.roof_mem hs)
    linarith only [h]
  rw [trunc,Icc_eq_empty_of_lt (by linarith : N < -N),setIntegral_empty,sub_zero]
  simpa using k.le_sup 0 (k.roof_mem hs)

private theorem above_roof (k : Width K R) {s y : ℝ}
    (hs : s ∈ Icc (-R) R) (hy : roof K s < y) :
    ∃ t : ℝ, supAt K t - t*s < y := by
  have out : (s,y) ∉ K := fun h => hy.not_ge (k.le_roof h)
  obtain ⟨f,c,below,above⟩ := geometric_hahn_banach_closed_point k.convex k.compact.isClosed out
  have coords (x z : ℝ) : f (x,z) = x*f (1,0) + z*f (0,1) := by
    have e : (x,z) = x • ((1,0) : P) + z • ((0,1) : P) := by ext <;> simp
    rw [e,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have cmp (z : P) (hz : z ∈ K) :
      z.1*f (1,0) + z.2*f (0,1) < s*f (1,0) + y*f (0,1) := by
    rw [← coords,← coords]
    exact (below z hz).trans above
  have pos : 0 < f (0,1) := by
    have p : s*f (1,0) + roof K s*f (0,1) < s*f (1,0) + y*f (0,1) :=
      cmp _ (k.roof_mem hs)
    exact pos_of_mul_pos_right (show 0 < (y - roof K s) * f (0,1) by linarith only [p])
      (sub_pos.mpr hy).le
  let t := f (1,0) / f (0,1)
  have tb : t * f (0,1) = f (1,0) := div_mul_cancel₀ _ pos.ne'
  obtain ⟨z,hz,eq⟩ := k.attains t
  refine ⟨t,?_⟩
  rw [← eq]
  apply (mul_lt_mul_iff_left₀ pos).mp
  calc
    _ = z.1*f (1,0) + z.2*f (0,1) - s*f (1,0) := by rw [← tb]; ring
    _ < _ := by linarith only [cmp z hz]

theorem Width.trunc_limit (k : Width K R) {s : ℝ} (hs : s ∈ Icc (-R) R) :
    Tendsto (fun N => trunc K N s) atTop (𝓝 (roof K s)) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha => .of_forall fun N => ha.trans_le (k.trunc_ge hs N),?_⟩
  intro y hy
  obtain ⟨t,ht⟩ := above_roof k hs hy
  filter_upwards [eventually_ge_atTop |t|] with N hN
  obtain ⟨m,_,eq,low⟩ := k.trunc_min s ((abs_nonneg t).trans hN)
  exact eq.trans_lt ((low t (abs_le.mp hN)).trans_lt ht)

end Matheron.Profile
