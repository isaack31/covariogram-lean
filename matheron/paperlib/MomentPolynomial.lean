import MomentLift
open Set MeasureTheory Module
open scoped Pointwise
noncomputable section
namespace Matheron.Fibre.Modes.Lift

variable {n : ℕ} {C D : Set Base} {r s : ℝ}

def eval (k : ℕ → ℕ → ℝ) (N : ℕ) (r s : ℝ) : ℝ :=
  ∑ ij ∈ Finset.antidiagonal N, k ij.1 ij.2 * r^ij.1 * s^ij.2

private theorem volume_poly (b : Signs n) (c : Shape C) (d : Shape D) :
    ∃ k : ℕ → ℕ → ℝ, ∀ r s : ℝ, 0 ≤ r → 0 ≤ s →
      volume.real (tower b (r+s) (r • C + s • D)) = eval k (n+2) r s := by
  let : (volume : Measure Base).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : (volume : Measure (Space n)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let E := EuclideanSpace ℝ (Fin (n+2))
  let e : E ≃ₗ[ℝ] Space n := LinearEquiv.ofFinrankEq _ _ (by
    simp [E,Space,Base,Aux,finrank_prod,add_comm])
  obtain ⟨a,ha,vol⟩ := Mean.Frame.affine_volume e 0
  have as_body (S : Set Base) (h : Shape S) : ∃ K : ConvexBody E,
      e '' (K : Set E) = tower b 1 S := by
    obtain ⟨k,v,w⟩ := body b h
    exact ⟨⟨e.symm '' tower b 1 S,v.linear_image e.symm.toLinearMap,
      k.image e.symm.toLinearMap.continuous_of_finiteDimensional,w.image _⟩,by
        change e '' (e.symm '' tower b 1 S) = _
        simp [image_image]⟩
  obtain ⟨K,x⟩ := as_body _ c
  obtain ⟨L,y⟩ := as_body _ d
  refine ⟨fun i _ => ((n+2).choose i : ℝ) * Convex.mixedVolumePair i (K : Set E) (L : Set E) / a,
    fun r s hr hs => ?_⟩
  have m := vol (r • K + s • L : ConvexBody E).isCompact
  rw [Convex.volumeReal_smul_add_smul_eq_sum_choose_mul_mixedVolumePair K L hr hs] at m
  have id : e '' ((r • K + s • L : ConvexBody E) : Set E) =
      tower b (r+s) (r • C + s • D) := by
    change e '' (r • (K : Set E) + s • (L : Set E)) = _
    rw [image_add,image_smul_set,image_smul_set,x,y,sum b c d hr hs]
  simp only [sub_zero] at m
  rw [← id]
  apply mul_left_cancel₀ ha.ne'
  rw [← m,eval,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => ((n+2).choose i : ℝ) * Convex.mixedVolumePair i (K : Set E) (L : Set E) / a *
      r^i * s^j),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

def sign (z : Bool) : ℝ := if z then 1 else -1

def factor (b : Signs n) := ∏ i, sign (b i)

private theorem power (t : ℝ) (x : Base) :
    height x ^ n = ∑ b : Signs n, factor b * ∏ i, top b t x i := by
  let f (z : Bool) := sign z * (2*t + if z then height x else 0)
  have ex : ∑ z : Bool, f z = height x := by simp [f,sign]
  have u := Fintype.prod_sum (fun _ : Fin n => f)
  simp only [ex,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at u
  rw [u]
  exact Finset.sum_congr rfl fun b _ => by rw [factor,← Finset.prod_mul_distrib];rfl

theorem weighted (b : Signs n) (c : Shape C) (d : Shape D) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    volume.real (tower b (r+s) (r • C + s • D)) =
    ∫ x in r • C + s • D, ∏ i, top b (r+s) x i := by
  let T := tower b (r+s) (r • C + s • D)
  have k : IsCompact T := by
    unfold T
    rw [sum b c d hr hs]
    exact ((body b c).1.smul r).add ((body b d).1.smul s)
  have k' := (c.compact.smul r).add (d.compact.smul s)
  have int : Integrable (T.indicator (fun _ => (1:ℝ)))
      ((volume : Measure Base).prod (volume : Measure (Aux n))) :=
    (integrable_indicator_iff k.measurableSet).mpr (integrableOn_const k.measure_lt_top.ne)
  change volume.real T = _
  rw [← setIntegral_one_eq_measureReal,Measure.volume_eq_prod,← integral_indicator k.measurableSet,
    integral_prod _ int,← integral_indicator k'.measurableSet]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ r • C + s • D
  · have h : 0 ≤ top b (r+s) x := by
      obtain ⟨_,⟨y,hy,rfl⟩,_,⟨z,hz,rfl⟩,rfl⟩ := hx
      rw [top_add]
      exact add_nonneg (smul_nonneg hr (pos b c hy)) (smul_nonneg hs (pos b d hz))
    rw [indicator_of_mem hx]
    trans ∫ _ in Icc (0 : Aux n) (top b (r+s) x), (1:ℝ)
    · rw [← integral_indicator measurableSet_Icc]
      exact integral_congr_ae (Filter.Eventually.of_forall fun w => by
        simp [T,tower,Set.indicator,hx])
    rw [setIntegral_one_eq_measureReal,measureReal_def,Real.volume_Icc_pi_toReal h]
    simp
  · rw [indicator_of_notMem hx]
    simp [T,tower,Set.indicator,hx]

def realMoment (n : ℕ) (S : Set Base) := ∫ x in S, height x ^ n

/-- All orders, including zero and either degenerate scale. -/
theorem polynomial (c : Shape C) (d : Shape D) (n : ℕ) :
    ∃ k : ℕ → ℕ → ℝ, ∀ r s : ℝ, 0 ≤ r → 0 ≤ s →
      realMoment n (r • C + s • D) = eval k (n+2) r s := by
  choose k h using fun b : Signs n => volume_poly b c d
  refine ⟨fun i j => ∑ b : Signs n, factor b * k b i j,fun r s hr hs => ?_⟩
  have kc := (c.compact.smul r).add (d.compact.smul s)
  have ct (b : Signs n) : Continuous (fun x => factor b * ∏ i, top b (r+s) x i) := by
    apply continuous_const.mul
    apply continuous_finsetProd (s := Finset.univ) (f := fun i x => top b (r+s) x i)
    intro i _
    simp only [top]
    split
    · unfold height;fun_prop
    · exact continuous_const
  unfold realMoment
  simp_rw [power (r+s) (n := n)]
  rw [integral_finsetSum _ (fun b _ => (ct b).continuousOn.integrableOn_compact kc)]
  simp_rw [integral_const_mul,← weighted _ c d hr hs,h _ _ _ hr hs,eval,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Matheron.Fibre.Modes.Lift
