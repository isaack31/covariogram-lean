import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Bases
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

/-! A common sequence of powers detects the maximal modulus at
countably many centres. Square summability allows infinitely many
terms, including ties at the maximum. -/
open Filter Set Metric
open scoped Topology
noncomputable section
namespace Matheron.Contact

theorem simultaneous_phases {ι : Type*} [Countable ι]
    (p : ι → ℂ) (hp : ∀ i, ‖p i‖ = 1) :
    ∃ d : ℕ → ℕ, StrictMono d ∧
      ∀ i, Tendsto (fun j => p i ^ d j) atTop (𝓝 1) := by
  let x : ι → Circle := fun i =>
    ⟨p i,mem_sphere_zero_iff_norm.mpr (hp i)⟩
  obtain ⟨d,hd,h⟩ := (mapClusterPt_one_atTop_pow x).tendsto_subseq
  refine ⟨d,hd,fun i => ?_⟩
  have hi : Tendsto (fun j => x i ^ d j) atTop (𝓝 (1 : Circle)) := by
    simpa only [Function.comp_apply,Pi.pow_apply,Pi.one_apply] using tendsto_pi_nhds.mp h i
  have hc : Continuous (Circle.coeHom : Circle → ℂ) := continuous_subtype_val
  have t := (hc.tendsto 1).comp hi
  simp only [map_one] at t
  exact t

theorem phase_sum {u : ℕ → ℂ} {d : ℕ → ℕ}
    (hu : ∀ i, ‖u i‖ ≤ 1) (hs : Summable (fun i => ‖u i‖ ^ 2))
    (hd : Tendsto d atTop atTop)
    (phase : ∀ i, ‖u i‖ = 1 → Tendsto (fun n => u i ^ d n) atTop (𝓝 1)) :
    ∃ S : Finset ℕ, (∀ i, i ∈ S ↔ ‖u i‖ = 1) ∧
      Tendsto (fun n => ∑' i, u i ^ d n) atTop (𝓝 (S.card : ℂ)) := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (hs.tendsto_atTop_zero.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)))
  have fin : {i | ‖u i‖ = 1}.Finite := by
    apply (finite_lt_nat N).subset
    intro i hi
    change ‖u i‖ = 1 at hi
    exact lt_of_not_ge fun h => by
      have t : ‖u i‖ ^ 2 < 1 := hN i h
      simp [hi] at t
  let S := fin.toFinset
  have mem (i : ℕ) : i ∈ S ↔ ‖u i‖ = 1 := fin.mem_toFinset
  let g (i : ℕ) : ℂ := if i ∈ S then 1 else 0
  have eq : (∑' i, g i) = (S.card : ℂ) := by
    rw [tsum_eq_sum (s := S) (fun i hi => by simp [g,hi])]
    calc
      _ = ∑ _i ∈ S, (1:ℂ) := Finset.sum_congr rfl fun i hi => by simp [g,hi]
      _ = _ := by simp
  refine ⟨S,mem,?_⟩
  rw [← eq]
  apply tendsto_tsum_of_dominated_convergence (f := fun n i => u i ^ d n) hs
  · intro i
    by_cases h : i ∈ S
    · simpa [g,h] using phase i ((mem i).mp h)
    · have lt := lt_of_le_of_ne (hu i) (mt (mem i).mpr h)
      simpa [g,h,Function.comp_def] using
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one lt).comp hd
  · filter_upwards [hd.eventually (eventually_ge_atTop 2)] with n hn i
    rw [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg _) (hu i) hn

/-- An eventual lower bound with one common subsequence. A separate
limsup at each centre would not suffice for weak compactness. -/
theorem detect_maxima {ι : Type*} [Countable ι] (b : ι → ℕ → ℂ) (W : ι → ℝ)
    (pos : ∀ x, 0 < W x) (bd : ∀ x i, ‖b x i‖ ≤ W x)
    (att : ∀ x, ∃ i, ‖b x i‖ = W x) (sq : ∀ x, Summable (fun i => ‖b x i‖ ^ 2)) :
    ∃ d : ℕ → ℕ, StrictMono d ∧ ∀ x, ∀ u : ℝ, 0 < u → u < W x →
      ∀ᶠ n in atTop, u ^ d n ≤ ‖∑' i, b x i ^ d n‖ := by
  let v (x : ι) (i : ℕ) := b x i / (W x : ℂ)
  have vn (x : ι) (i : ℕ) : ‖v x i‖ = ‖b x i‖ / W x := by
    unfold v
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (pos x).le]
  let I := {p : ι × ℕ | ‖v p.1 p.2‖ = 1}
  obtain ⟨d,hd,ph⟩ := simultaneous_phases (fun p : I => v p.val.1 p.val.2)
    (fun p => p.property)
  refine ⟨d,hd,?_⟩
  intro x u hu lt
  have sqv : Summable (fun i => ‖v x i‖ ^ 2) := by
    simp only [vn,div_pow]
    exact (sq x).div_const _
  have small (i : ℕ) : ‖v x i‖ ≤ 1 := by rw [vn]; exact (div_le_one (pos x)).mpr (bd x i)
  obtain ⟨S,mem,lim⟩ := phase_sum small sqv hd.tendsto_atTop
    (fun i hi => ph ⟨(x,i),hi⟩)
  obtain ⟨i,hi⟩ := att x
  have card : 0 < S.card := Finset.card_pos.mpr
    ⟨i,(mem i).mpr (by rw [vn,hi,div_self (pos x).ne'])⟩
  have nz : 0 < ‖(S.card : ℂ)‖ := norm_pos_iff.mpr (by exact_mod_cast card.ne')
  have vanish := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hu (pos x)).le
    ((div_lt_one (pos x)).mpr lt)).comp hd.tendsto_atTop
  obtain ⟨c,cp,cs⟩ := exists_between nz
  filter_upwards [vanish.eventually (gt_mem_nhds cp),lim.norm.eventually (lt_mem_nhds cs)]
    with n low high
  have hn := lt_trans (show (u/W x) ^ d n < c from low) high
  change (u/W x) ^ d n < ‖∑' i, v x i ^ d n‖ at hn
  simp only [v,div_pow,tsum_div_const,norm_div,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (pos x).le] at hn
  exact ((div_lt_div_iff_of_pos_right (pow_pos (pos x) (d n))).mp hn).le

theorem power_sum_bound {b : ℕ → ℂ} {v B : ℝ} {d : ℕ}
    (hv : 0 ≤ v) (hb : ∀ i, ‖b i‖ ≤ v)
    (hs : Summable (fun i => ‖b i‖ ^ 2))
    (hB : (∑' i, ‖b i‖ ^ 2) ≤ B) (hd : 2 ≤ d) :
    ‖∑' i, b i ^ d‖ ≤ v ^ (d-2) * B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hB (pow_nonneg hv _))
  apply tsum_of_norm_bounded (hs.hasSum.mul_left (v ^ (d-2)))
  intro i
  rw [norm_pow]
  calc
    ‖b i‖ ^ d = ‖b i‖ ^ (d-2) * ‖b i‖ ^ 2 := by rw [← pow_add,Nat.sub_add_cancel hd]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hb i) _) (sq_nonneg _)

theorem power_absorb {u v : ℝ} (B : ℝ) (hv : 0 ≤ v) (hu : v < u) :
    ∀ᶠ d : ℕ in atTop, v ^ (d-2) * B ≤ u ^ d := by
  have p := hv.trans_lt hu
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hv p.le) ((div_lt_one p).mpr hu)).comp (tendsto_sub_atTop_nat 2)
  have lim : Tendsto (fun d : ℕ => (v/u) ^ (d-2) * B) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_mul] using t.mul_const B
  filter_upwards [lim.eventually (gt_mem_nhds (pow_pos p 2)),eventually_ge_atTop 2] with d h hd
  change (v/u) ^ (d-2) * B < u ^ 2 at h
  rw [div_pow,div_mul_eq_mul_div,div_lt_iff₀ (pow_pos p _)] at h
  exact h.le.trans_eq (by rw [mul_comm,← pow_add,Nat.sub_add_cancel hd])

end Matheron.Contact
