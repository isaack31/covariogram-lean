import RecenterWave
import ProfileLayers

/-! A strict sublevel bend forces nonvanishing at the origin also
for improper integrals. A plateau at the minimum is allowed. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Matheron.Contact
open MeasureTheory Real Jumps

namespace SupportedPhase
variable (p : SupportedPhase)

private theorem centered_zero (h : p.φ (p.atSlope 0) = 0) (u : ℝ) :
    p.centered 0 u = p.φ (p.atSlope 0 + u) := by simp [centered,h]

theorem origin_length (cl : p.ClosedCuts) (h : p.φ (p.atSlope 0) = 0) {v : ℝ} (hv : 0 ≤ v) :
    phaseLength p.domain p.φ v = p.reach 0 (-1) v + p.reach 0 1 v := by
  let c := p.atSlope 0
  let L := p.reach 0 (-1) v
  let R := p.reach 0 1 v
  have sg : |(-1:ℝ)| = 1 := by norm_num
  have lp : 0 ≤ L := (p.reach_mem cl sg 0 hv).1
  have rp : 0 ≤ R := (p.reach_mem cl abs_one 0 hv).1
  have ray {σ x : ℝ} (hs : |σ| = 1) (hx : 0 ≤ x) :
      c + σ*x ∈ phaseCut p.domain p.φ v ↔ x ≤ p.reach 0 σ v := by
    rw [p.reach_iff cl hs 0 hv hx]
    simp only [ray,phaseCut,mem_ofPred_eq,hx,true_and,p.centered_zero h,c]
  have sub : phaseCut p.domain p.φ v = Icc (c-L) (c+R) := by
    ext x
    rcases le_total x c with e|e
    · have a := ray sg (sub_nonneg.mpr e)
      rw [show c + -1*(c-x) = x by ring] at a
      rw [a,mem_Icc]
      change c-x ≤ L ↔ _
      constructor
      · intro H; constructor <;> linarith
      · intro H; linarith [H.1,H.2]
    · have a := ray abs_one (sub_nonneg.mpr e)
      rw [one_mul,show c+(x-c)=x by ring] at a
      rw [a,mem_Icc]
      change x-c ≤ R ↔ _
      constructor
      · intro H; constructor <;> linarith
      · intro H; linarith [H.1,H.2]
  rw [phaseLength,sub,volume_real_Icc_of_le (by linarith)]
  change c+R-(c-L) = L+R
  ring

private theorem first_band {ψ : ℝ → ℝ} (s : Half ψ)
    (h : s.sine 0 = 0) (hz : s.D 0 = 0) {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) :
    s.D u = u * s.D 1 := by
  have e : 1 ≤ 2*π := by linarith [Real.pi_gt_three]
  have a := s.linear h u ⟨hu.1.le,hu.2.trans e⟩
  have b := s.linear h 1 ⟨zero_le_one,e⟩
  simp only [grid_zero,zero_add,Half.length,hz,one_mul] at a b
  rw [a,b]

theorem nonzero_of_bend (cl : p.ClosedCuts) (h : p.φ (p.atSlope 0) = 0)
    {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1)
    (bend : u * phaseLength p.domain p.φ 1 < phaseLength p.domain p.φ u) : p.H 1 0 ≠ 0 := by
  intro zero
  have sg : |(-1:ℝ)| = 1 := by norm_num
  let l := p.half cl sg 0
  let r := p.half cl abs_one 0
  have z : Tendsto (fun n => ‖l.cut 1 0 n + r.cut 1 0 n‖) atTop (𝓝 0) := by
    have e := p.half_limit cl zero_lt_one 0 0
    rw [add_zero,zero,norm_zero] at e
    exact e
  have m : Measurable (p.centered 0) := ((p.measurable.comp
    (measurable_const.add measurable_id)).sub measurable_const).sub (measurable_const.mul measurable_id)
  obtain ⟨both,hl,hr⟩ := l.vanishing r m z
  rw [p.origin_length cl h one_pos.le,p.origin_length cl h hu.1.le] at bend
  change u * (l.D 1 + r.D 1) < l.D u + r.D u at bend
  rw [first_band l (both 0).1 hl hu,first_band r (both 0).2 hr hu,mul_add] at bend
  exact lt_irrefl _ bend

end SupportedPhase

end Matheron.Contact
