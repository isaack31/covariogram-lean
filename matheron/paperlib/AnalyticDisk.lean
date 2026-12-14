import CircleLimit
import RayLimit

open Filter Set Metric Real
open scoped Topology RealInnerProductSpace ComplexConjugate
noncomputable section
namespace Matheron.Liu

/-- A continuous upper test on a circle, avoiding division at the two
points where the real part vanishes. -/
def DiskInequality {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : C(E,ℝ)) : Prop :=
  ∀ (x y : E) (q : ℂ → ℝ), Continuous q →
    (∀ z ∈ sphere (0:ℂ) 1, z.re ≠ 0 → 2 * z.re^2 * a (x + z.re⁻¹ • y) ≤ q z) →
    a x ≤ circleAverage q 0 1

variable {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ → ℕ}
    {f g : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ) → ℂ}
    {a b : C(EuclideanSpace ℝ (Fin n),ℝ)}
local notation "V" => EuclideanSpace ℝ (Fin n)

private def disk (x y : V) (w : ℂ) := (1+w^2) • axis x + (2*w) • axis y

private theorem rim_disk (x y : V) {z : ℂ} (hz : z ∈ sphere (0:ℂ) 1) (nz : z.re ≠ 0) :
    disk x y z = ((2:ℂ) * z.re * z) • axis (x + z.re⁻¹ • y) := by
  have norm : ‖z‖ = 1 := by simpa [mem_sphere] using hz
  have unit : z * conj z = 1 := by rw [Complex.mul_conj',norm]; norm_num
  have id : 1+z^2 = (2:ℂ)*z.re*z := by
    have e := Complex.add_conj z
    push_cast at e
    rw [← e]
    linear_combination -unit
  have hr : (z.re:ℂ) ≠ 0 := by exact_mod_cast nz
  rw [disk,id,map_add,← axis_scale,smul_add,smul_smul,Complex.ofReal_inv]
  congr 2
  field_simp

theorem axis_disk (hK : Body K) (hk : StrictMono k)
    (af : AnalyticOnNhd ℂ f univ) (ag : AnalyticOnNhd ℂ g univ)
    (tf : FiniteType f) (tg : FiniteType g) (herm : ∀ v, f (bar v) = conj (f v))
    (prod : ∀ v, exponentialTransform K v = f v * g v)
    (fa : AxisGrowth f k a) (gb : AxisGrowth g k b) (sum : ∀ x, hK.support 0 x = a x + b x) :
    DiskInequality a := by
  intro x y q hq htest
  have an : AnalyticOnNhd ℂ (disk x y) univ := by
    intro w _
    unfold disk
    fun_prop
  have ctr : disk x y 0 = axis x := by
    simp only [disk,zero_pow (by decide : 2 ≠ 0),add_zero,one_smul,mul_zero]
    apply ContinuousLinearMap.ext
    intro v
    simp
  let p (m : ℕ) (z : ℂ) := logMean (Scales.grid (k m)) f (disk x y z)
  have st (m : ℕ) := logMean_disk (Scales.grid (k m)) af an
  obtain ⟨C,hC⟩ := tf.logMean_bound ((isCompact_sphere (0:ℂ) 1).image
    (continuousOn_univ.mp an.continuousOn))
  refine circle_upper (p := p) (M := C) (fun m => (st m).1) hq
    (fun m z hz => hC (k m) _ ⟨z,hz,rfl⟩) ?_ ?_
  · obtain ⟨s,t,bound⟩ := fa.lower hk x
    refine ⟨s,t,fun m => (bound m).trans ?_⟩
    exact ctr ▸ (st m).2
  · intro z hz nz
    have id : ((2 : ℂ) * z.re * z).re = 2 * z.re^2 := by
      simp only [Complex.mul_re,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat,
        Complex.ofReal_re,Complex.ofReal_im]
      ring
    have hpos : 0 < ((2 : ℂ) * z.re * z).re := by rw [id]; positivity
    obtain ⟨s,t,r⟩ := ray_upper hK hk af ag tf tg herm prod fa gb sum (x + z.re⁻¹ • y) hpos
    refine ⟨s,_,t,by rw [id]; exact htest z hz nz,fun m => ?_⟩
    unfold p
    rw [rim_disk x y hz nz]
    exact r m

end Matheron.Liu
