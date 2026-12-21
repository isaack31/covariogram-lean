import GridSampling
import IntervalExtrusion

/-! A single Fourier zero compares the widths of four parallelograms.
Allow a zero width in an individual section. Only sums must have interior. -/
open Set Filter MeasureTheory Matheron.Contact Matheron.Boundary
open scoped Pointwise Topology
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Coords" => (X ≃L[ℝ] (ℝ × ℝ))
variable {I J : Set (X × X)} {F : Family I} {G : Family J}

namespace Rectangles

def box (a b : ℝ) := Icc (-a) a ×ˢ Icc (-b) b

structure InFrame (e : Coords) (A : Set X) (a b : ℝ) : Prop where
  width : 0 ≤ a
  height : 0 ≤ b
  image : e '' A = box a b

variable {e : Coords} {A B : Set X} {a b d h : ℝ}

theorem InFrame.swap (s : InFrame e A a b) :
    InFrame (e.trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)) A b a := by
  refine ⟨s.height,s.width,?_⟩
  change (fun z => Prod.swap (e z)) '' A = _
  rw [← image_image Prod.swap e A,s.image]
  ext ⟨x,y⟩
  constructor
  · rintro ⟨⟨u,v⟩,mem,eq⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (v,u) = (x,y) from eq)
    exact ⟨mem.2,mem.1⟩
  exact fun mem => ⟨(y,x),⟨mem.2,mem.1⟩,rfl⟩

theorem InFrame.add (s : InFrame e A a b) (t : InFrame e B d h) :
    InFrame e (A+B) (a+d) (b+h) := by
  refine ⟨add_nonneg s.width t.width,add_nonneg s.height t.height,?_⟩
  rw [image_add,s.image,t.image,box,box,box,prod_add_prod_comm,
    Icc_add_Icc (neg_le_self s.width) (neg_le_self t.width),
    Icc_add_Icc (neg_le_self s.height) (neg_le_self t.height),neg_add,neg_add]

theorem InFrame.pos (s : InFrame e A a b) (body : Body A) : 0 < a ∧ 0 < b := by
  have full : (interior (e '' A)).Nonempty :=
    (body.full.image e).mono (e.isOpenMap.image_interior_subset _)
  rw [s.image,box,interior_prod_eq,interior_Icc,interior_Icc] at full
  obtain ⟨_,⟨l,r⟩,p,q⟩ := full
  constructor <;> linarith

def probe (z : ℂ) : (ℝ × ℝ) →L[ℝ] ℂ :=
  z • Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem separate (z : ℂ) :
    Fibre.laplace (box a b) (probe z) =
      Fibre.moment z (Icc (-a) a) * (volume.real (Icc (-b) b) : ℂ) := by
  unfold Fibre.laplace box
  rw [Measure.volume_eq_prod,← Measure.prod_restrict]
  have eq := integral_prod_mul (μ := volume.restrict (Icc (-a) a))
    (ν := volume.restrict (Icc (-b) b)) (fun x => Complex.exp (z * x)) (fun _ => 1)
  simp only [mul_one,setIntegral_const,Complex.real_smul] at eq
  exact eq

theorem moment_zero {z : ℂ} (ha : 0 < a) (hb : 0 < b) (nz : z ≠ 0) :
    Fibre.laplace (box a b) (probe z) = 0 ↔
      Complex.exp (z*a) - Complex.exp (z*(-a:ℝ)) = 0 := by
  have vol : (volume.real (Icc (-b) b) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by rw [Real.volume_real_Icc_of_le (neg_le_self hb.le)]; linarith)
  rw [separate,Fibre.interval_moment nz (neg_le_self ha.le),mul_eq_zero,or_iff_left vol,
    div_eq_zero_iff,or_iff_left nz]

private def wave (t : ℝ) := probe ((t:ℂ)*Complex.I)

private theorem test {t : ℝ} (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) :
    Fibre.laplace (box a b) (wave t) = 0 ↔ Real.sin (t*a) = 0 := by
  let z := (t:ℂ)*Complex.I
  have nz : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') Complex.I_ne_zero
  have diff : Complex.exp (z*a) - Complex.exp (z*(-a:ℝ)) =
      (Real.sin (t*a):ℂ) * (2 * Complex.I) := by
    rw [Complex.ofReal_neg,mul_neg,show z * a = ((t*a:ℝ):ℂ)*Complex.I by
      unfold z; rw [Complex.ofReal_mul,mul_right_comm],← neg_mul,Complex.exp_mul_I,
      Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,Complex.ofReal_sin]
    ring
  rw [wave,moment_zero ha hb nz,diff,mul_eq_zero,or_iff_left (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) Complex.I_ne_zero),
    Complex.ofReal_eq_zero]

theorem InFrame.first_zero (sa : InFrame e A a b) (ab : Body A) :
    ∃ w : X →L[ℝ] ℂ, Fibre.laplace A w = 0 ∧
      ∀ {U : Set X} {u v : ℝ}, InFrame e U u v → Body U → u < a → Fibre.laplace U w ≠ 0 := by
  let : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨c,nz,ch⟩ := Fibre.linear_laplace e
  obtain ⟨p,_⟩ := sa.pos ab
  let t := Real.pi / a
  have pt : 0 < t := div_pos Real.pi_pos p
  have atπ : t * a = Real.pi := div_mul_cancel₀ _ p.ne'
  have eval {U : Set X} {u v : ℝ} (s : InFrame e U u v) (body : Body U) :
      Fibre.laplace U ((wave t).comp e.toContinuousLinearMap) = 0 ↔ Real.sin (t*u) = 0 := by
    change exponentialTransform U _ = 0 ↔ _
    rw [ch body.compact,s.image]
    rw [mul_eq_zero,or_iff_right nz,test pt (s.pos body).1 (s.pos body).2]
  have off {u : ℝ} (hu : 0 < u) (lt : u < a) : Real.sin (t*u) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos pt hu)
      ((mul_lt_mul_of_pos_left lt pt).trans_eq atπ)).ne'
  exact ⟨_,(eval sa ab).mpr (by rw [atπ,Real.sin_pi]),fun s k lt =>
    mt (eval s k).mp (off (s.pos k).1 lt)⟩

/-- At the first zero of the widest sum, both cross sums would have
strictly positive sine. This rules out two strict increases. -/
theorem ordered {A' B' : Set X} {a' b' d' h' : ℝ}
    (sa : InFrame e A a b) (sa' : InFrame e A' a' b')
    (sb : InFrame e B d h) (sb' : InFrame e B' d' h')
    (ab : Body (A+B)) (ab' : Body (A+B')) (a'b : Body (A'+B))
    (cross : FourSum A A' B B') (ha : a' < a) (hd : d' < d) : False := by
  obtain ⟨w,c0,off⟩ := (sa.add sb).first_zero ab
  have c1 := off (sa.add sb') ab' (by linarith)
  have c2 := off (sa'.add sb) a'b (by linarith)
  have zero := cross w
  rw [c0,zero_mul] at zero
  exact mul_ne_zero c1 c2 zero.symm

end Rectangles
end Matheron.DoubleTilt
