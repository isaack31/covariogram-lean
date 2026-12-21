import FibreIntegral
import Laplace
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! In coordinates with horizontal projection [−1,1], the area transform
on the horizontal axis is the cosine transform of the even slice length. -/
open Set MeasureTheory Matheron.Fibre
open scoped Pointwise
noncomputable section
namespace Matheron.FourRays

def width (D : Set (ℝ × ℝ)) (s : ℝ) : ℝ := volume.real (slice D s)

structure Panel (D : Set (ℝ × ℝ)) : Prop where
  compact : IsCompact D
  convex : Convex ℝ D
  sym : ∀ p : ℝ × ℝ, p ∈ D → -p ∈ D
  proj : Prod.fst '' D = Icc (-1) 1

local instance : (volume : Measure ℝ).IsNegInvariant :=
  ⟨(LinearIsometryEquiv.neg ℝ (E := ℝ)).measurePreserving.map_eq⟩

namespace Panel
variable {D : Set (ℝ × ℝ)} (h : Panel D)

include h

theorem ends {s : ℝ} (hs : s ∈ Icc (-1:ℝ) 1) :
    ∃ u v, (s,u) ∈ D ∧ (s,v) ∈ D ∧ u-v = width D s := by
  have ne : (slice D s).Nonempty := by
    rw [← h.proj] at hs
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := hs
    exact ⟨b,hp⟩
  have k := slice_compact h.compact s
  have eq := eq_Icc_of_connected_compact ((slice_convex h.convex s).isConnected ne) k
  refine ⟨_,_,k.sSup_mem ne,k.sInf_mem ne,?_⟩
  exact ((congrArg (fun T : Set ℝ => volume.real T) eq).trans
    (Real.volume_real_Icc_of_le (csInf_le_csSup ne k.bddBelow k.bddAbove))).symm

theorem bound {s u v : ℝ} (hu : (s,u) ∈ D) (hv : (s,v) ∈ D) :
    u-v ≤ width D s := by
  have k := slice_compact h.compact s
  have ne : (slice D s).Nonempty := ⟨u,hu⟩
  have eq := eq_Icc_of_connected_compact ((slice_convex h.convex s).isConnected ne) k
  exact (sub_le_sub (le_csSup k.bddAbove (show u ∈ slice D s from hu))
    (csInf_le k.bddBelow (show v ∈ slice D s from hv))).trans_eq
      ((congrArg (fun T : Set ℝ => volume.real T) eq).trans
        (Real.volume_real_Icc_of_le (csInf_le_csSup ne k.bddBelow k.bddAbove))).symm

theorem concave : ConcaveOn ℝ (Icc (-1) 1) (width D) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb e
  obtain ⟨u,v,xu,xv,ex⟩ := h.ends hx
  obtain ⟨s,t,ys,yt,ey⟩ := h.ends hy
  have hi : (a*x+b*y,a*u+b*s) ∈ D := h.convex xu ys ha hb e
  have lo : (a*x+b*y,a*v+b*t) ∈ D := h.convex xv yt ha hb e
  simp only [smul_eq_mul,← ex,← ey]
  linarith only [h.bound hi lo]

omit h in
private theorem width_even (neg : ∀ p : ℝ × ℝ, p ∈ D → -p ∈ D) (x : ℝ) : width D (-x) = width D x := by
  have sym (p : ℝ × ℝ) : -p ∈ D ↔ p ∈ D :=
    ⟨fun hp => by simpa only [neg_neg] using neg _ hp,neg p⟩
  have e : slice D (-x) = -(slice D x) := by
    ext y
    change (-x,y) ∈ D ↔ (x,-y) ∈ D
    have g : (-x,- -y) ∈ D ↔ (x,-y) ∈ D := sym (x,-y)
    rwa [neg_neg] at g
  simp only [width,e,measureReal_def,Measure.measure_neg]

theorem even (x : ℝ) : width D (-x) = width D x := width_even h.sym x

theorem decreasing : AntitoneOn (width D) (Icc 0 1) := by
  intro x hx y hy hxy
  have u : -y ∈ Icc (-1:ℝ) 1 := ⟨neg_le_neg hy.2,by linarith [hy.1]⟩
  have v : y ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hy.1],hy.2⟩
  have a := h.concave.min_le_of_mem_Icc u v
    (show x ∈ Icc (-y) y from ⟨by linarith [hy.1,hx.1],hxy⟩)
  simpa only [h.even,min_self] using a

omit h

private def weighted (D : Set (ℝ × ℝ)) (t s : ℝ) :=
  Complex.exp (↑(t*s)*Complex.I) * (width D s : ℂ)

private theorem separate_width (k : IsCompact D) (t : ℝ) : Integrable (weighted D t) ∧
    (∫ p in D, Complex.exp (↑(t*p.1)*Complex.I)) = ∫ s, weighted D t s := by
  let ℓ : ℝ →L[ℝ] ℂ := ((t:ℂ)*Complex.I) • Complex.ofRealCLM
  have hl (s : ℝ) : ℓ s = ↑(t*s)*Complex.I := by
    simp only [ℓ,smul_apply,Complex.ofRealCLM_apply,
      smul_eq_mul,Complex.ofReal_mul]
    ring
  obtain ⟨gi,zi⟩ := Fibre.separate k ℓ 0
  have eg : Fibre.weight D ℓ 0 = weighted D t := by
    funext s
    simp only [Fibre.weight,Fibre.moment,hl,zero_mul,Complex.exp_zero,
      setIntegral_const,Complex.real_smul,mul_one,weighted,width]
  rw [eg] at gi zi
  simp only [Fibre.Z,hl,zero_mul,add_zero] at zi
  exact ⟨gi,zi⟩

private theorem combine (neg : ∀ p : ℝ × ℝ, p ∈ D → -p ∈ D) (t s : ℝ) :
    weighted D t (-s) + weighted D t s = ↑(2 * (Real.cos (t*s)*width D s)) := by
  simp only [weighted,width_even neg,mul_neg,Complex.ofReal_neg,Complex.exp_mul_I,Complex.cos_neg,
    Complex.sin_neg,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_cos]
  ring

private theorem fold_interval {H : ℝ} (pos : 0 ≤ H) {g : ℝ → ℂ} (gi : Integrable g)
    (off : ∀ s, s ∉ Icc (-H) H → g s = 0) :
    (∫ s, g s) = ∫ s in Ioc (0:ℝ) H, g (-s) + g s := by
  have ng : Integrable (fun s => g (-s)) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable gi
  have left : (∫ s in (-H)..0, g s) = ∫ s in Ioc (0:ℝ) H, g (-s) := by
    rw [← intervalIntegral.integral_of_le pos,
      intervalIntegral.integral_comp_neg,neg_zero]
  have ig : IntervalIntegrable g volume (-H) 0 := gi.intervalIntegrable
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero off,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (neg_le_self pos),
    ← intervalIntegral.integral_add_adjacent_intervals ig gi.intervalIntegrable,left,
    intervalIntegral.integral_of_le pos,← integral_add ng.integrableOn gi.integrableOn]

theorem strip_transform (k : IsCompact D) (neg : ∀ p : ℝ × ℝ, p ∈ D → -p ∈ D)
    {H : ℝ} (pos : 0 ≤ H) (strip : ∀ p ∈ D, |p.1| ≤ H) (t : ℝ) :
    Integrable (fun s => Real.cos (t*s)*width D s) ∧
    (∫ p in D, Complex.exp (↑(t*p.1)*Complex.I)) =
    ↑(2 * ∫ s in Ioc (0:ℝ) H, Real.cos (t*s)*width D s) := by
  let g := weighted D t
  obtain ⟨gi,zi⟩ := separate_width k t
  change Integrable g at gi
  change (∫ p in D, Complex.exp (↑(t*p.1)*Complex.I)) = ∫ s, g s at zi
  have off : ∀ s, s ∉ Icc (-H) H → g s = 0 := by
    intro s hs
    have em : slice D s = ∅ :=
      eq_empty_of_forall_notMem fun y hy => hs (abs_le.mp (strip (s,y) hy))
    simp only [g,weighted,width,em,measureReal_empty,Complex.ofReal_zero,mul_zero]
  constructor
  · have re : Integrable (fun s => (g s).re) := gi.re
    simpa only [g,weighted,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
      sub_zero,Complex.exp_ofReal_mul_I_re] using re
  rw [zi,fold_interval pos gi off]
  have rhs (f : ℝ → ℝ) : (↑(2 * ∫ s in Ioc (0:ℝ) H, f s) : ℂ) =
      ∫ s in Ioc (0:ℝ) H, ↑(2 * f s) := by
    rw [← integral_const_mul,integral_complex_ofReal]
  rw [rhs (fun s => Real.cos (t*s)*width D s)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun s => combine neg t s)

include h in
theorem transform (t : ℝ) : (∫ p in D, Complex.exp (↑(t*p.1)*Complex.I)) =
    ↑(2 * ∫ s in Ioc (0:ℝ) 1, Real.cos (t*s)*width D s) := by
  apply (strip_transform h.compact h.sym zero_le_one _ t).2
  intro p hp
  apply abs_le.mpr
  change p.1 ∈ Icc (-1:ℝ) 1
  rw [← h.proj]
  exact ⟨p,hp,rfl⟩

end Panel
end Matheron.FourRays
