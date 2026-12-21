import SlabSequence

/-! Select the sign of the physical frequency, then normalize by
the height. Both choices keep the same positive imaginary part. -/
open Set MeasureTheory MeasureTheory.Measure Filter Matheron.Boundary
open scoped NNReal Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Contact
open Tangential
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (E ≃L[ℝ] (X × Y))

open Liu Metric
open scoped ComplexConjugate
variable {K L : Set E} {e : Frame} {D : Set X} {hd : Body D} {n : X}
    {v z : ℕ → V} {w : ℕ → ℂ} {h : ℕ → ℝ} {b : ℝ}

/-- The two bodies have the same projected domain in this frame.
The residual physical frequency tends to zero in operator norm. -/
def RealPole (K L : Set E) (z : ℕ → V) (D : Set X) (hd : Body D) (n : X) (h : ℕ → ℝ)
    (escape : Prop := False) : Prop :=
  ∃ (e : Frame) (v : ℕ → V) (w : ℕ → ℂ) (b : ℝ),
    RealContact K e D hd n ∧ RealContact L e D hd n ∧
    Tendsto v atTop (𝓝 0) ∧ 0 < b ∧
    (escape → Tendsto (fun j => |(w j).re|) atTop atTop) ∧
    ∀ᶠ j in atTop, z j = v j + w j • baseAxis e n ∧
      0 < (w j).im ∧ (w j).im * h j = b ∧ h j * ‖w j‖ ≤ 1

theorem RealPole.pick {escape : Prop} (p : RealPole K L z D hd n h escape)
    {k : ℕ → ℕ} (mono : StrictMono k) :
    ∃ (φ : ℕ → ℕ) (J : Set E) (e : Frame) (d t : ℕ → V) (w : ℕ → ℂ) (b : ℝ),
      StrictMono φ ∧ RealContact J e D hd n ∧ Tendsto d atTop (𝓝 0) ∧ 0 < b ∧
      (escape → Tendsto (fun j => |(w j).re|) atTop atTop) ∧
      ((J = K ∧ ∀ j, t j = z (k (φ j))) ∨ (J = L ∧ ∀ j, t j = bar (-z (k (φ j))))) ∧
      ∀ j, t j = d j + w j • baseAxis e n ∧ 0 ≤ (w j).re ∧
        0 < (w j).im ∧ (w j).im * h (k (φ j)) = b ∧ h (k (φ j)) * ‖w j‖ ≤ 1 := by
  obtain ⟨e,v,w,b,hk,hl,lim,pb,esc,ev⟩ := p
  have data := mono.tendsto_atTop.eventually ev
  by_cases pos : ∃ᶠ j in atTop, 0 ≤ (w (k j)).re
  · obtain ⟨φ,mφ,good⟩ := extraction_of_frequently_atTop (pos.and_eventually data)
    refine ⟨φ,K,e,_,fun j => z (k (φ j)),fun j => w (k (φ j)),b,mφ,hk,
      lim.comp (mono.comp mφ).tendsto_atTop,pb,
      fun h => (esc h).comp (mono.comp mφ).tendsto_atTop,.inl ⟨rfl,fun _ => rfl⟩,fun j =>
        ⟨(good j).2.1,(good j).1,(good j).2.2⟩⟩
  have neg : ∀ᶠ j in atTop, (w (k j)).re < 0 := by
    simpa only [not_frequently,not_le] using pos
  obtain ⟨φ,mφ,good⟩ := extraction_of_frequently_atTop (neg.and data).frequently
  have sm := (bar_continuous.tendsto _).comp (lim.neg.comp (mono.comp mφ).tendsto_atTop)
  rw [neg_zero,show bar (0:V) = 0 by ext1 x; simp [bar_apply]] at sm
  refine ⟨φ,L,e,_,fun j => bar (-z (k (φ j))),fun j => -conj (w (k (φ j))),b,mφ,hl,
    sm,pb,?_,.inr ⟨rfl,fun _ => rfl⟩,fun j => ?_⟩
  · intro h
    simp only [Complex.neg_re,Complex.conj_re,abs_neg]
    exact (esc h).comp (mono.comp mφ).tendsto_atTop
  obtain ⟨negw,link,pw,scale,bd⟩ := good j
  simp only [Complex.neg_re,Complex.conj_re,Complex.neg_im,Complex.conj_im,neg_neg,
    norm_neg,Complex.norm_conj]
  refine ⟨?_,(neg_pos.mpr negw).le,pw,scale,bd⟩
  rw [link]
  ext1 x
  change conj (-(v (k (φ j)) x + w (k (φ j)) * (⟪n,(e x).1⟫:ℂ))) =
    conj (-(v (k (φ j)) x)) + -conj (w (k (φ j))) * (⟪n,(e x).1⟫:ℂ)
  rw [map_neg,map_add,map_mul,Complex.conj_ofReal,map_neg,neg_mul,neg_add]

theorem normalized_pole (pb : 0 < b)
    (data : ∀ j, 0 ≤ (w j).re ∧ 0 < (w j).im ∧
      (w j).im * h j = b ∧ h j * ‖w j‖ ≤ 1) :
    ∃ (ψ : ℕ → ℕ) (ζ : ℂ) (a : ℕ → ℝ), StrictMono ψ ∧
      0 ≤ ζ.re ∧ 0 < ‖ζ‖ ∧ ‖ζ‖ ≤ 1 ∧
      Tendsto (fun j => (b:ℂ) * (a j + Complex.I)) atTop (𝓝 ζ) ∧
      ∀ j, 0 ≤ a j ∧ w (ψ j) = ((a j:ℂ)+Complex.I) * (w (ψ j)).im := by
  let f (j : ℕ) := (h j:ℂ) * w j
  have ph j := pos_of_mul_pos_right ((data j).2.2.1.trans_gt pb) (data j).2.1.le
  have ball (j : ℕ) : f j ∈ closedBall (0:ℂ) 1 := by
    unfold f
    rw [mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_of_nonneg (ph j).le]
    exact (data j).2.2.2
  obtain ⟨ζ,bound,ψ,mψ,lim⟩ := (isCompact_closedBall (0:ℂ) 1).tendsto_subseq ball
  have re : 0 ≤ ζ.re := by
    apply ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp lim)
    intro j
    simp only [Function.comp_apply,f,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_nonneg (ph _).le (data _).1
  have im : ζ.im = b := by
    refine tendsto_nhds_unique_of_eventuallyEq
      ((Complex.continuous_im.tendsto _).comp lim) tendsto_const_nhds ?_
    filter_upwards with j
    simp only [Function.comp_apply,f,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact (mul_comm _ _).trans (data _).2.2.1
  rw [mem_closedBall,dist_zero_right] at bound
  let a (j : ℕ) := (w (ψ j)).re/(w (ψ j)).im
  have eq j : w (ψ j) = ((a j:ℂ)+Complex.I) * (w (ψ j)).im := by
    have nonzero := (data (ψ j)).2.1.ne'
    unfold a
    rw [add_mul,← Complex.ofReal_mul,div_mul_cancel₀ _ nonzero,mul_comm Complex.I,Complex.re_add_im]
  refine ⟨ψ,ζ,a,mψ,re,(pb.trans_eq im.symm).trans_le (Complex.im_le_norm _),bound,
    lim.congr (fun j => ?_),fun j => ⟨div_nonneg (data _).1 (data _).2.1.le,eq j⟩⟩
  change (h (ψ j):ℂ) * w (ψ j) = _
  rw [eq j,← (data (ψ j)).2.2.1,Complex.ofReal_mul]
  ring

end Matheron.Contact
