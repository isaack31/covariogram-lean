import NormalTail
import PolygonChord

/-! A sufficient test on the area transform alone. The normalization
may include the determinant of the affine chart. The two factors
need neither separate asymptotics nor a reality condition. -/
open Set MeasureTheory Filter Matheron.Boundary Matheron.Liu
open scoped Real Topology Pointwise ComplexConjugate RealInnerProductSpace
noncomputable section
namespace Matheron.DoubleTilt.Turn

local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "V" => (X →L[ℝ] ℂ)
variable {S : Set X} {u v : X} {s : ℕ → ℂ} {n : ℕ} {F G : V → ℂ}

def coord (u v : X) (n : ℕ) (w z : ℂ) : V :=
  (w / π) • fourierAxis u + ((n*π + z)/π) • fourierAxis v

def rescale (u v : X) (s : ℕ → ℂ) (F : V → ℂ) (n : ℕ) (w z : ℂ) :=
  s n * F (coord u v n w z)

def SideLimit (S : Set X) (u v : X) (s : ℕ → ℂ) : Prop :=
  TendstoLocallyUniformly (fun n => Function.uncurry (rescale u v s (exponentialTransform S) n))
    (fun p => sinc p.1 * Complex.sin p.2) atTop

def Regular (S : Set X) (u v : X) (n : ℕ) (c d R : ℝ) : Prop :=
  ∀ w z : ℝ, |w-c| ≤ R → |z-d| ≤ R → exponentialTransform S (coord u v n w z) = 0 →
    fderiv ℂ (exponentialTransform S) (coord u v n w z) ≠ 0

def RegularColumns (S : Set X) (u v : X) : Prop :=
  ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop, ∃ p ∈ Icc (1:ℕ) 3,
    Regular S u v n (p*π) 0 (4*r) ∧ Regular S u v n (p*π) π (4*r)

theorem analytic (u v : X) (s : ℕ → ℂ) (h : AnalyticOnNhd ℂ F univ) (n : ℕ) :
    Differentiable ℂ (Function.uncurry (rescale u v s F n)) := by
  have df : Differentiable ℂ F := fun w => (h w (mem_univ _)).differentiableAt
  have dc : Differentiable ℂ (Function.uncurry (coord u v n)) := by
    unfold Function.uncurry coord
    fun_prop
  exact (differentiable_const _).mul (df.comp dc)

theorem on_axis (u v : X) (hs : s n ≠ 0) :
    Axis (rescale u v s F) (fun z => radialValue F v (z/π)) n := by
  intro z
  have e : (0:ℂ) • fourierAxis u = 0 := zero_smul ℂ (fourierAxis u)
  simp only [rescale,coord,zero_div,e,zero_add,radialValue,mul_eq_zero,hs,false_or]

private theorem conjugate (body : Body S) (sym : -S = S) (u v : X) (n : ℕ) (w z : ℂ) :
    exponentialTransform S (coord u v n (conj w) (conj z)) =
      conj (exponentialTransform S (coord u v n w z)) := by
  let a := coord u v n (conj w) (conj z)
  have bar (x : X) : (-a) x = conj (coord u v n w z x) := by
    have ax (y : X) : axis y x = (⟪y,x⟫:ℂ) := rfl
    simp [a,coord,fourierAxis,ax]
    ring
  have e := neg_laplace body.compact a
  rw [sym] at e
  change exponentialTransform S a = exponentialTransform S (-a) at e
  rw [e,exponentialTransform,exponentialTransform,← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp only [bar,Complex.exp_conj]

private theorem product_eq (u v : X) (s : ℕ → ℂ) (fact : ∀ t, exponentialTransform S t = F t * G t)
    (n : ℕ) (w z : ℂ) :
    rescale u v s F n w z * rescale u v 1 G n w z =
      s n * exponentialTransform S (coord u v n w z) := by
  simp only [rescale,Pi.one_apply,fact,one_mul,mul_assoc]

theorem Regular.separate {c d R : ℝ} (h : Regular S u v n c d R)
    (df : AnalyticOnNhd ℂ F univ) (dg : AnalyticOnNhd ℂ G univ)
    (fact : ∀ t, exponentialTransform S t = F t * G t) (hs : s n ≠ 0) :
    Separate (rescale u v s F n) (rescale u v 1 G n) c d R := by
  intro w z hw hz a b
  let t := coord u v n w z
  have ef : F t = 0 := (mul_eq_zero.mp a).resolve_left hs
  have eg : G t = 0 := by simpa only [rescale,Pi.one_apply,one_mul] using b
  apply h w z hw hz ((fact _).trans (mul_eq_zero_of_left ef _))
  change fderiv ℂ (exponentialTransform S) t = 0
  have eq : exponentialTransform S = F * G := funext fact
  rw [eq,fderiv_mul (df t (mem_univ _)).differentiableAt (dg t (mem_univ _)).differentiableAt]
  ext1 x
  simp [ef,eg]

theorem scale_tail (h : Tail (fun z => radialValue F v (z/π))) :
    ∃ T : ℝ, ∀ t : ℝ, T ≤ t → radialValue F v t ≠ 0 := by
  obtain ⟨T,ht⟩ := h
  refine ⟨T/π,fun t le => ?_⟩
  have nz : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have bound := ht (t*π) ((div_le_iff₀ Real.pi_pos).mp le)
  simpa only [Complex.ofReal_mul,mul_div_cancel_right₀ _ nz] using bound

theorem SideLimit.nonzero (lim : SideLimit S u v s) : ∀ᶠ n in atTop, s n ≠ 0 := by
  let p := ((0:ℂ),(π:ℂ)/2)
  have cut := tendstoLocallyUniformly_iff_forall_isCompact.mp lim {p} isCompact_singleton
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp cut 1 one_pos] with n hn
  intro e
  have bad := hn p rfl
  simp [Function.uncurry,rescale,e,p,sinc_zero,Complex.sin_pi_div_two] at bad

theorem side_sine (lim : SideLimit S u v s)
    (fact : ∀ t, exponentialTransform S t = F t * G t) :
    SineLimit (rescale u v s F) (rescale u v 1 G) := by
  have eq : (fun n => Function.uncurry (rescale u v s F n * rescale u v 1 G n)) =
      fun n => Function.uncurry (rescale u v s (exponentialTransform S) n) := by
    funext n p
    exact product_eq u v s fact n p.1 p.2
  unfold SineLimit
  rwa [eq]

theorem rescale_conjugate (body : Body S) (sym : -S = S) (u v : X)
    (fact : ∀ t, exponentialTransform S t = F t * G t) (hs : s n ≠ 0) :
    ConjugateZeros (rescale u v s F n) (rescale u v 1 G n) := by
  intro w z hit
  rw [product_eq u v s fact] at hit
  rw [product_eq u v s fact,conjugate body sym,(mul_eq_zero.mp hit).resolve_left hs,
    map_zero,mul_zero]

theorem single_tail (body : Body S) (sym : -S = S) (one : supportValue S 0 v = 1)
    (lim : SideLimit S u v s)
    (regular : RegularColumns S u v) : SingleTail S := by
  intro F G df dg fact
  have scale := lim.nonzero
  have product := side_sine lim fact
  have cols : Columns (rescale u v s F) (rescale u v 1 G) := by
    filter_upwards [regular] with r law
    filter_upwards [law,scale] with n cert hs
    obtain ⟨p,hp,left,right⟩ := cert
    exact ⟨p,hp,left.separate df dg fact hs,right.separate df dg fact hs⟩
  have agree : ∀ᶠ n in atTop, ConjugateZeros (rescale u v s F n) (rescale u v 1 G n) ∧
      Axis (rescale u v s F) (fun z => radialValue F v (z/π)) n ∧
      Axis (rescale u v 1 G) (fun z => radialValue G v (z/π)) n := by
    filter_upwards [scale] with n hs
    exact ⟨rescale_conjugate body sym u v fact hs,on_axis u v hs,on_axis u v (by simp)⟩
  rcases tail product cols (analytic u v s df) (analytic u v 1 dg) agree with h|h
  · exact ⟨F,by simp,v,one,scale_tail h⟩
  exact ⟨G,by simp,v,one,scale_tail h⟩

end Matheron.DoubleTilt.Turn
