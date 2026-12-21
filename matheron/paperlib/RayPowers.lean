import FiniteRays
import CommonMoments

/-! The reciprocal power sums of all zeros of the actual shifted
factor are polynomials in the slope, including at collisions.
The normalization of a ray removes its constant coefficient. -/
open Set Filter Polynomial
open scoped Topology
noncomputable section
namespace Matheron.Liu

def rayLogCoeff (f : ℂ → ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => deriv f 0
  | n+2 => -(powerMoment (mult f) (n+2) / ((n+2 : ℕ) : ℂ))

theorem Ray.log_coeff {f : ℂ → ℂ} (hf : Ray f) :
    HasFPowerSeriesAt (fun t => Complex.log (f t))
      (FormalMultilinearSeries.ofScalars ℂ (rayLogCoeff f)) 0 := by
  let H := fun t => logProduct (mult f) t + t * deriv f 0
  have sm := hf.small (m := mult f) (fun _ => le_rfl)
  have hs : HasFPowerSeriesAt H
      (FormalMultilinearSeries.ofScalars ℂ (rayLogCoeff f)) 0 := by
    rw [hasFPowerSeriesAt_iff']
    filter_upwards [sm] with t ht
    simp only [sub_zero,FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul]
    rw [← hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,rayLogCoeff,pow_zero,
      pow_one,mul_zero,zero_add,H,add_sub_cancel_right]
    exact hf.sums.log_series ht
  have hz : H 0 = 0 := by simp [H,logProduct]
  have hi : Tendsto (fun t => (H t).im) (𝓝 0) (𝓝 0) := by
    simpa [hz,Function.comp_def] using (Complex.continuous_im.tendsto (H 0)).comp hs.continuousAt
  apply hs.congr
  filter_upwards [sm,hi.eventually
    (Ioo_mem_nhds (neg_neg_of_pos Real.pi_pos) Real.pi_pos)] with t ht hπ
  have eq : f t = Complex.exp (H t) := by
    rw [hf.reconstruct,← hf.sums.exp_logProduct ht,← Complex.exp_add]
    unfold H
    rw [mul_comm,add_comm]
  rw [eq,Complex.log_exp hπ.1 hπ.2.le]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "V" => (E →L[ℝ] ℂ)
local notation "P" => FormalMultilinearSeries ℂ (E →L[ℝ] ℂ) ℂ

theorem term_slope (p : P) (d : ℕ) (l r : V) :
    ∃ q : ℂ[X], q.natDegree ≤ d ∧ ∀ z : ℂ, q.eval z = term p d (l + z • r) := by
  classical
  let F (s : Finset (Fin d)) (a : Fin d → V) (z : ℂ) :=
    fun i => if i ∈ s then l + z • r else a i
  let M := (p d).toMultilinearMap
  have aux (s : Finset (Fin d)) (a : Fin d → V) :
      ∃ q : ℂ[X], q.natDegree ≤ s.card ∧ ∀ z, q.eval z = M (F s a z) := by
    induction s using Finset.induction_on generalizing a with
    | empty => exact ⟨C (M a),by simp,by simp [F]⟩
    | @insert i s hi ih =>
      obtain ⟨q,hq,eq⟩ := ih (Function.update a i l)
      obtain ⟨b,hb,eb⟩ := ih (Function.update a i r)
      refine ⟨q + X*b,?_,fun z => ?_⟩
      · rw [Finset.card_insert_of_notMem hi]
        apply (natDegree_add_le _ _).trans
        refine max_le (by omega) (natDegree_mul_le.trans ?_)
        rw [natDegree_X]
        omega
      · have upd (v : V) : Function.update (F s a z) i v = F s (Function.update a i v) z := by
          funext j
          by_cases h : j = i <;> simp [F,h,hi]
        have e : F (insert i s) a z = Function.update (F s a z) i (l + z • r) := by
          funext j
          by_cases h : j = i <;> simp [F,h]
        rw [eval_add,eval_mul,eval_X,eq,eb,e,M.map_update_add,M.map_update_smul,upd,upd,
          smul_eq_mul,RingHom.id_apply]
  simpa [F,M,term] using aux Finset.univ (fun _ => l)

theorem FiniteType.power_polynomial {g : V → ℂ} (ht : FiniteType g)
    (an : AnalyticOnNhd ℂ g univ) (v l r : V) (nv : g v ≠ 0) (d : ℕ) (hd : 2 ≤ d) :
    ∃ q : ℂ[X], q.natDegree ≤ d ∧ ∀ z : ℂ, q.eval z =
      powerMoment (mult (fun t : ℂ => g (v + t • (l + z • r)) / g v)) d := by
  let H := fun u : V => g (v+u) / g v
  have one : H 0 = 1 := by simp [H,nv]
  have a : AnalyticAt ℂ H 0 :=
    ((an (v+0) (mem_univ _)).comp (analyticAt_const.add analyticAt_id)).div_const
  obtain ⟨p,hp⟩ := a.clog (by rw [one]; exact Complex.one_mem_slitPlane)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨q,b,eq⟩ := term_slope p (n+2) l r
  refine ⟨C (-((n+2:ℕ):ℂ)) * q,natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact b),?_⟩
  intro z
  let u := l + z • r
  let f := fun t : ℂ => g (v+t • u) / g v
  have ray : Ray f := ht.shifted_ray an v u nv
  have hc : HasFPowerSeriesAt (fun t => Complex.log (f t))
      (p.compContinuousLinearMap (along u)) 0 := by
    have e : HasFPowerSeriesAt (fun x => Complex.log (H x)) p (along u 0) := by
      rwa [map_zero]
    exact e.compContinuousLinearMap
  have id := congrArg (fun w : FormalMultilinearSeries ℂ ℂ ℂ => w.coeff (n+2))
    (hc.eq_formalMultilinearSeries ray.log_coeff)
  rw [along_coeff,FormalMultilinearSeries.coeff_ofScalars,rayLogCoeff] at id
  rw [eval_mul,eval_C,eq]
  change -((n+2:ℕ):ℂ) * term p (n+2) u = powerMoment (mult f) (n+2)
  have nz : ((n+2:ℕ):ℂ) ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
  rw [id,neg_mul_neg,mul_div_cancel₀ _ nz]

end Matheron.Liu
