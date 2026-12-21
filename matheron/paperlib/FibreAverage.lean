import TiltZeros
import MinimumContacts

/-! A scalar condition on the mean volume of the fibres suffices for
the first contact. The fibres need not minimize volume or converge
pointwise in shape. -/
open Set MeasureTheory Filter Matheron.Contact Matheron.Liu
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "Frame" => (E ≃L[ℝ] (X × Y))

theorem deficit_tilt {D : Set X} (hD : Body D) {u : X} {q : X → ℝ}
    (iq : IntegrableOn q D) {r : ℝ} (avg : Tendsto (tiltedMean D u q) atTop (𝓝 r)) (M : ℝ) :
    Tendsto (tiltedMean D u (fun x => M * (r - q x))) atTop (𝓝 0) := by
  have lim := ((tendsto_const_nhds (x := r)).sub avg).const_mul M
  rw [sub_self,mul_zero] at lim
  refine lim.congr' (Eventually.of_forall fun t => ?_)
  let w (x : X) := Real.exp ⟪t • u,x⟫
  have cw : Continuous w := Real.continuous_exp.comp (innerSL ℝ (t • u)).continuous
  have iw : IntegrableOn w D := cw.continuousOn.integrableOn_compact hD.compact
  have jw := iq.continuousOn_mul cw.continuousOn hD.compact
  change M * (r - tiltedMean D u q t) = (∫ x in D, w x * (M * (r - q x))) / laplace D (t • u)
  have eq (x : X) : w x * (M * (r - q x)) = M * (w x * r - w x * q x) := by ring
  simp_rw [eq]
  rw [integral_const_mul,integral_sub (iw.mul_const r) jw,integral_mul_const,
    show (∫ x in D, w x) = laplace D (t • u) from rfl, mul_div_assoc,sub_div,
    mul_div_cancel_left₀ _ (hD.laplace_pos _).ne']
  rfl

variable {K : Set E} (e : Frame)

theorem weighted_fibre {J : Set (X × Y)} (k : IsCompact J)
    (hD : Body (Prod.fst '' J)) (a x : X)
    (face : ∀ y ∈ Prod.fst '' J, ⟪a,y⟫ = hD.support 0 a → y = x)
    (avg : Tendsto (tiltedMean (Prod.fst '' J) a (fun y => volume.real (sec4 J y)))
      atTop (𝓝 (volume.real (sec4 J x))))
    {A : X → ℂ} {G : Y → ℂ} (ca : Continuous A) (cg : Continuous G)
    {f : X → ℂ} (i : IntegrableOn f (Prod.fst '' J))
    {Bf : ℝ} (bf : ∀ y ∈ Prod.fst '' J, ‖f y‖ ≤ Bf)
    (split : ∀ y, f y = A y * ∫ z in sec4 J y, G z) :
    Tendsto (fun t : ℝ => (∫ y in Prod.fst '' J, (Real.exp ⟪t • a,y⟫ : ℂ) * f y) /
      (laplace (Prod.fst '' J) (t • a) : ℂ)) atTop (𝓝 (f x)) := by
  let q (y : X) := volume.real (sec4 J y)
  let I (y : X) := ∫ z in sec4 J y, G z
  obtain ⟨iq,L,bq⟩ := fibreIntegral_bounds k (continuous_const (y := (1:ℝ)))
  have one : fibreIntegral J (fun _ => (1:ℝ)) = q := by
    ext1 y
    simp [q,fibreIntegral]
  rw [one] at iq bq
  simp only [Real.norm_eq_abs] at bq
  obtain ⟨B,hB⟩ := (k.image continuous_snd).exists_bound_of_continuousOn cg.continuousOn
  obtain ⟨_,R,bI⟩ := fibreIntegral_bounds k (F := fun p => G p.2) (cg.comp continuous_snd)
  let M := ‖A x‖ * |B|
  have hm : 0 ≤ M := by unfold M; positivity
  have small : Tendsto (fun y => ‖A y-A x‖ * R + (2*M) * volume.real (sec4 J y \ sec4 J x))
      (𝓝 x) (𝓝 0) := by
    simpa using ((((ca.tendsto x).sub (tendsto_const_nhds (x := A x))).norm.mul_const R).add
      ((sec4_excess k x).const_mul (2*M)))
  have ir : IntegrableOn (fun _ => q x) (Prod.fst '' J) :=
    integrableOn_const hD.compact.measure_lt_top.ne
  refine tilted_complex_of_deficit hD a x face i (g := fun y => M * (q x - q y))
    ((ir.sub iq).const_mul M)
    (deficit_tilt hD iq avg M) ?_ (M := Bf + ‖f x‖ + M * L) ?_
  · intro ε he
    filter_upwards [small.eventually (gt_mem_nhds he)] with y hy
    intro hd
    refine lt_of_le_of_lt ?_ hy
    rw [split,split]
    change ‖A y * I y - A x * I x‖ - M * (q x - q y) ≤ _
    rw [show A y * I y - A x * I x = (A y-A x) * I y + A x * (I y-I x) by ring]
    apply sub_le_iff_le_add.mpr
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left (bI y hd) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (sec4_integral_gap k x y cg hB) (norm_nonneg (A x)))).trans ?_
    change ‖A y-A x‖ * R + ‖A x‖ * (|B| * (2 * _ + (q x - q y))) ≤ _
    unfold M q
    exact le_of_eq (by ring)
  · intro y hd
    have b : ‖f y‖ ≤ Bf := bf y hd
    have vol : q y ≤ L := (le_abs_self (q y)).trans (bq y hd)
    linarith only [norm_sub_le (f y) (f x),b,mul_le_mul_of_nonneg_left vol hm,
      mul_nonneg hm (show 0 ≤ q x from measureReal_nonneg)]

theorem fibre_limit_of_volume (hK : Body K) (hD : Body (Prod.fst '' (e '' K)))
    (a x : X) (face : ∀ y ∈ Prod.fst '' (e '' K), ⟪a,y⟫ = hD.support 0 a → y = x)
    (avg : Tendsto (tiltedMean (Prod.fst '' (e '' K)) a
      (fun y => volume.real (sec4 (e '' K) y))) atTop (𝓝 (volume.real (sec4 (e '' K) x)))) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ u : V, Tendsto (fun t : ℝ =>
      exponentialTransform K (u + (t:ℂ) • baseAxis e a) / (laplace (Prod.fst '' (e '' K)) (t • a) : ℂ))
      atTop (𝓝 (c * fibreIntegral (e '' K) (fibreWeight e u) x)) := by
  obtain ⟨c,nz,ident⟩ := transform_fubini e hK
  refine ⟨c,nz,fun u => ?_⟩
  have k := hK.compact.image e.continuous
  have wt : Continuous (fibreWeight e u) := (u.continuous.comp e.symm.continuous).cexp
  obtain ⟨i,Bf,bf⟩ := fibreIntegral_bounds k wt
  simp_rw [ident,mul_div_assoc]
  exact (weighted_fibre k hD a x face avg (A := fun y => Complex.exp (u (e.symm (y,0))))
    (G := fun z => Complex.exp (u (e.symm (0,z)))) (by fun_prop) (by fun_prop) i bf
    (weight_sep e u)).const_mul c

theorem shifted_fibre_limit (hK : Body K) (hD : Body (Prod.fst '' (e '' K)))
    (a x : X) (face : ∀ y ∈ Prod.fst '' (e '' K), ⟪a,y⟫ = hD.support 0 a → y = x)
    (pos : 0 < volume.real (sec4 (e '' K) x))
    (avg : Tendsto (tiltedMean (Prod.fst '' (e '' K)) a
      (fun y => volume.real (sec4 (e '' K) y))) atTop (𝓝 (volume.real (sec4 (e '' K) x))))
    (u : V) :
    Tendsto (fun t => shiftedTilt K (baseAxis e a) t u) atTop
      (𝓝 (fibreIntegral (e '' K) (fibreWeight e u) x / (volume.real (sec4 (e '' K) x) : ℂ))) := by
  obtain ⟨c,nz,lim⟩ := fibre_limit_of_volume e hK hD a x face avg
  have den := lim 0
  have unit : fibreIntegral (e '' K) (fibreWeight e 0) x =
      (volume.real (sec4 (e '' K) x) : ℂ) := by
    simp [fibreIntegral,fibreWeight,Complex.real_smul]
  rw [unit] at den
  simp only [zero_add] at den
  have l := (lim u).div den (mul_ne_zero nz (Complex.ofReal_ne_zero.mpr pos.ne'))
  rw [mul_div_mul_left _ _ nz] at l
  refine l.congr fun t => ?_
  exact div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr (hD.laplace_pos (t • a)).ne') _ _

end Matheron.Boundary
