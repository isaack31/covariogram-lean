import SlabPhase

/-! A real contact and a vanishing perturbation give the physical
charts, the Jacobian bound and the column identity on one body. -/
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

structure RealContact (K : Set E) (e : Frame) (D : Set X) (hd : Body D) (n : X) : Prop where
  body : Body K
  proj : Prod.fst '' (e '' K) = D
  limit : ∃ p, 0 < fibreVolume (e '' K) p ∧ (∀ y ∈ D, ⟪n,y⟫ = hd.support 0 n → y = p) ∧
    Tendsto (tiltedMean D n (fibreVolume (e '' K))) atTop (𝓝 (fibreVolume (e '' K) p))

variable {K : Set E} {e : Frame} {D : Set X} {hd : Body D} {n : X}
    {v z : ℕ → V} {s l a h : ℕ → ℝ} {b : ℝ} {ζ : ℂ}

private theorem perturbation (hk : Body K) (small : Tendsto v atTop (𝓝 0)) (o : E) :
    ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ x ∈ K, ‖v j (x-o)‖ < ε := by
  intro ε pos
  obtain ⟨B,bd⟩ := hk.compact.exists_bound_of_continuousOn
    (show ContinuousOn (fun x => x-o) K from (continuous_id.sub continuous_const).continuousOn)
  have lim := small.norm.mul_const B
  rw [norm_zero,zero_mul] at lim
  filter_upwards [lim.eventually (gt_mem_nhds pos)] with j hj x hx
  exact ((v j).le_opNorm _).trans_lt
    ((mul_le_mul_of_nonneg_left (bd x hx) (norm_nonneg _)).trans_lt hj)

theorem RealContact.slabs (c : RealContact K e D hd n)
    (unit : ‖n‖ = 1) (ps : ∀ j, 0 < s j) (pl : ∀ j, 0 < l j) (pb : 0 < b)
    (freq : Tendsto (fun j => (b:ℂ) * (a j + Complex.I)) atTop (𝓝 ζ))
    (small : Tendsto v atTop (𝓝 0))
    (data : ∀ᶠ j in atTop, 0 ≤ a j ∧ s j*h j = b ∧
      z j = v j + (((a j:ℂ)+Complex.I)*s j) • baseAxis e n) :
    ∃ (m : ℂ) (C : ℝ) (A : ℕ → SlabChart) (W : ℕ → ℝ), 0 < C ∧
      (∀ᶠ j in atTop,
        let u := C / (h j*l j)
        0 ≤ u ∧ Represents ((A j).attenuate (a j)) K (z j) u) ∧
      (∀ j, W j = s j * normalWidth D n) ∧
      DepthChart A W a D n h b ∧ ColumnTrace A a D hd n h l b ζ m := by
  obtain ⟨F⟩ := ChordFrame.exists_frame unit
  let A (j : ℕ) := F.slab e D (ps j) (pl j) K (v j)
  let W (j : ℕ) := s j * normalWidth D n
  let C := Real.exp 1 * b / ChordFrame.jac e
  have pj := ChordFrame.jac_pos e
  have pc : 0 < C := div_pos (mul_pos (Real.exp_pos _) pb) pj
  obtain ⟨p,hp,face,avg⟩ := c.limit
  have pert := perturbation c.body small (F.origin e D)
  refine ⟨Complex.I * ↑(1 * fibreVolume (e '' K) p),C,A,W,pc,?_,fun _ => rfl,⟨?_⟩,pb,freq,?_,
    e '' K,p,F,1,c.body.compact.image e.continuous,c.proj,one_pos,hp,rfl,face,avg,?_⟩
  · filter_upwards [data,pert 1 one_pos] with j vj tiny
    have eq : C / (h j*l j) = Real.exp 1 * (s j / (ChordFrame.jac e * l j)) := by
      have hh := vj.2.1
      have ph := pos_of_mul_pos_right (hh.trans_gt pb) (ps j).le
      unfold C
      rw [← hh]
      field_simp
    dsimp only
    rw [eq]
    exact ⟨(mul_pos (Real.exp_pos _) (div_pos (ps j) (mul_pos pj (pl j)))).le,
      F.represents e D (ps j) (pl j) c.body hd c.proj vj.1 vj.2.2 tiny⟩
  · filter_upwards [data] with j hj
    obtain ⟨k,cv,range⟩ := F.chart_data e D (ps j) (pl j) (v j) c.body hd c.proj
    exact ⟨k,cv,hj.1,range,by unfold W; rw [← mul_assoc,mul_comm (h j),hj.2.1]⟩
  · intro ε pe
    filter_upwards [pert ε pe] with j hj
    rintro _ ⟨x,hx,rfl⟩
    unfold A
    rw [F.exponent]
    exact hj x hx
  filter_upwards [data] with j hj u _
  refine Or.inr ⟨rfl,0,fun _ => 0,fun t w => ?_⟩
  have mem := F.member e D (ps j) (pl j) K (v j) (h j*u) t w
  rw [← mul_assoc,hj.2.1] at mem
  rw [zero_add,add_zero]
  exact mem

end Matheron.Contact
