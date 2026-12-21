import FaceLayer
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! Vertical chord integration and the two extremal five-volumes.
The body may have curved or nonsmooth boundary. -/
open Set MeasureTheory Filter
open scoped ENNReal Pointwise Topology
noncomputable section
namespace Matheron.Contact.Facet
local notation "Y" => EuclideanSpace ℝ (Fin 5)

variable {S : Set (ℝ × Y)} {D : Set Y} {a b : Y → ℝ} {m H : ℝ} {z : ℕ → ℂ} {φ : Y → ℝ}

private theorem endpoints (k : IsCompact S) (lo : ∃ p, (m,p) ∈ S)
    (hi : ∃ p, (H,p) ∈ S) (span : ∀ t y, (t,y) ∈ S → t ∈ Icc m H) :
    ∃ a b : Y → ℝ, EndAt S (Prod.snd '' S) a m 1 ∧ EndAt S (Prod.snd '' S) b H (-1) := by
  let D := Prod.snd '' S
  let T (y : Y) := {t : ℝ | (t,y) ∈ S}
  have c (y) : IsCompact (T y) := by
    have e : T y = Prod.fst '' (S ∩ {p | p.2 = y}) := by
      ext t
      constructor
      · exact fun h => ⟨(t,y),⟨h,rfl⟩,rfl⟩
      rintro ⟨⟨u,v⟩,⟨h,rfl : v = y⟩,rfl⟩
      exact h
    rw [e]
    exact (k.inter_right (isClosed_eq continuous_snd continuous_const)).image continuous_fst
  have ne (y) (hy : y ∈ D) : (T y).Nonempty := by
    obtain ⟨⟨t,y⟩,ht,rfl⟩ := hy
    exact ⟨t,ht⟩
  have empty (y) (hy : y ∉ D) : T y = ∅ :=
    eq_empty_of_forall_notMem fun t ht => hy ⟨(t,y),ht,rfl⟩
  refine ⟨fun y => sInf (T y),fun y => sSup (T y),⟨.inl rfl,rfl,lo,?_,?_,?_,?_⟩,
    ⟨.inr rfl,rfl,hi,?_,?_,?_,?_⟩⟩
  · intro t y ht
    simpa using sub_nonneg.mpr (span _ _ ht).1
  · exact fun y hy => (c y).sInf_mem (ne _ hy)
  · intro t y ht
    simpa using (csInf_le (c y).bddBelow (show t ∈ T y from ht))
  · intro y hy
    simp [empty y hy]
  · intro t y ht
    simp [(span t y ht).2]
  · exact fun y hy => (c y).sSup_mem (ne _ hy)
  · intro t y ht
    linarith [le_csSup (c y).bddAbove (show t ∈ T y from ht)]
  intro y hy
  simp [empty y hy]

private theorem height_fubini (k : IsCompact S) (cv : Convex ℝ S)
    (A : EndAt S D a m 1) (B : EndAt S D b H (-1)) (cφ : Continuous φ) (w : ℂ) :
    w * (∫ x in S, (φ x.2 : ℂ) * Complex.exp (w * (x.1 : ℂ))) =
      ∫ y in D, (φ y : ℂ) * (Complex.exp (w * (b y : ℂ)) - Complex.exp (w * (a y : ℂ))) := by
  by_cases hz : w = 0
  · simp [hz]
  let F (x : ℝ × Y) := (φ x.2 : ℂ) * Complex.exp (w * (x.1 : ℂ))
  have i : Integrable (S.indicator F) ((volume : Measure ℝ).prod volume) :=
    (integrable_indicator_iff k.measurableSet).mpr
      ((show Continuous F by unfold F; fun_prop).continuousOn.integrableOn_compact k)
  have md : MeasurableSet D := by rw [A.proj]; exact (k.image continuous_snd).measurableSet
  change w * (∫ x in S, F x) = _
  rw [Measure.volume_eq_prod, ← integral_indicator k.measurableSet,
    integral_prod_symm _ i, ← integral_const_mul, ← integral_indicator md]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ D
  · rw [indicator_of_mem hy]
    have le : a y ≤ b y := by simpa using A.best _ _ (B.mem _ hy)
    have iff (t : ℝ) : (t,y) ∈ S ↔ t ∈ Icc (a y) (b y) := by
      constructor
      · intro ht
        exact ⟨by simpa using A.best t y ht,by linarith [B.best t y ht]⟩
      intro ht
      obtain ⟨i,j,hi,hj,ij,rfl⟩ := (Convex.mem_Icc le).mp ht
      have h := cv (A.mem y hy) (B.mem y hy) hi hj ij
      change (i*a y+j*b y,i • y+j • y) ∈ S at h
      rwa [← add_smul,ij,one_smul] at h
    have e : (fun t : ℝ => S.indicator F (t,y)) =
        (Icc (a y) (b y)).indicator (fun t : ℝ => (φ y : ℂ) * Complex.exp (w * (t : ℂ))) := by
      funext t
      by_cases ht : (t,y) ∈ S
      · rw [indicator_of_mem ht, indicator_of_mem ((iff t).mp ht)]
      rw [indicator_of_notMem ht, indicator_of_notMem (mt (iff t).mpr ht)]
    rw [e, integral_indicator measurableSet_Icc, integral_const_mul, mul_left_comm w,
      integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le le, integral_exp_mul_complex hz, mul_div_cancel₀ _ hz]
  rw [indicator_of_notMem hy]
  have zero (t : ℝ) : S.indicator F (t,y) = 0 := by
    apply indicator_of_notMem
    intro ht
    apply hy
    rw [A.proj]
    exact ⟨(t,y),ht,rfl⟩
  simp only [zero, integral_zero, mul_zero]

/-- At zeros in the right half-plane, the rear face would have to be
at least as large as the forward face. -/
theorem compare_faces (k : IsCompact S) (cv : Convex ℝ S) (lo : ∃ p, (m,p) ∈ S)
    (hi : ∃ p, (H,p) ∈ S) (span : ∀ t y, (t,y) ∈ S → t ∈ Icc m H)
    (cφ : Continuous φ) (pos : ∀ y, 0 ≤ φ y) (reg : Regular z)
    (zeros : ∀ j, (∫ x in S, (φ x.2 : ℂ) * Complex.exp (z j * (x.1 : ℂ))) = 0) :
    mass φ {y | (H,y) ∈ S} ≤ mass φ {y | (m,y) ∈ S} := by
  obtain ⟨a,b,A,B⟩ := endpoints k lo hi span
  let D := Prod.snd '' S
  have ub : ∀ t y, (t,y) ∈ S → t ≤ H := fun t y ht => (span _ _ ht).2
  have id (j : ℕ) : (∫ y in D, (φ y : ℂ) * value H (z j) (b y)) = ∫ y in D, (φ y : ℂ) * value H (z j) (a y) := by
    rw [← sub_eq_zero, ← integral_sub (end_int B k ub cφ pos (reg.1 j)) (end_int A k ub cφ pos (reg.1 j))]
    have e (y : Y) : (φ y : ℂ) * value H (z j) (b y) - (φ y : ℂ) * value H (z j) (a y) =
        Complex.exp (-(z j * (H:ℂ))) * ((φ y : ℂ) *
          (Complex.exp (z j * (b y : ℂ)) - Complex.exp (z j * (a y : ℂ)))) := by
      unfold value
      rw [← mul_sub, mul_left_comm _ (φ y : ℂ)]
      congr 1
      rw [mul_sub,← Complex.exp_add,← Complex.exp_add]
      push_cast
      congr 2 <;> ring
    simp_rw [e]
    rw [integral_const_mul,← height_fubini k cv A B cφ,zeros,mul_zero,mul_zero]
  let T := mass φ {y | (H,y) ∈ S}
  let U := mass φ {y | (m,y) ∈ S}
  have t0 : 0 ≤ T := integral_nonneg pos
  have u0 : 0 ≤ U := integral_nonneg pos
  have t := (end_limit A k cv ub cφ pos reg).sub (end_limit B k cv ub cφ pos reg)
  have lim : Tendsto (fun j => (U : ℂ) * value H (z j) m) atTop (𝓝 (T:ℂ)) := by
    have l := (tendsto_const_nhds (x := (T:ℂ))).sub t
    rw [sub_zero,sub_zero] at l
    refine l.congr fun j => ?_
    change (T:ℂ) - (((∫ y in D, (φ y : ℂ) * value H (z j) (a y)) - ↑U * value H (z j) m) -
      ((∫ y in D, (φ y : ℂ) * value H (z j) (b y)) - ↑T * value H (z j) H)) = _
    rw [id,show value H (z j) H = 1 by simp [value]]
    ring
  have bound : ∀ j, ‖(U:ℂ) * value H (z j) m‖ ≤ U := by
    intro j
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg u0]
    apply mul_le_of_le_one_right u0
    unfold value
    rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
      sub_zero,Real.exp_le_one_iff]
    obtain ⟨p,hp⟩ := lo
    exact mul_nonpos_of_nonneg_of_nonpos (reg.1 j) (sub_nonpos.mpr (ub _ p hp))
  have bnd := le_of_tendsto lim.norm (Eventually.of_forall bound)
  rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg t0] at bnd

end Matheron.Contact.Facet
