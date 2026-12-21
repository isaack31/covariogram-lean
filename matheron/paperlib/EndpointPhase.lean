import EndpointTilt
import SingleContact
import PhaseShell
import EndpointGeometry

/-! The two real estimates for a segment contact are applied to the
actual four-dimensional body times a parameter interval. Fubini gives
the product of the shifted section transform and the uniform segment
transform, with a common phase at the selected endpoint. -/
open Set MeasureTheory Filter Matheron.Contact Matheron.Liu
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.Boundary.Endpoint
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "W" => (X →L[ℝ] ℂ)
local notation "P" => ((X × X) × ℝ)
variable {J : Set (X × X)} {m u v c b d e y : X}

def frequency (u v : X) (t : ℝ) : W := (t:ℂ) • axis u + Complex.I • axis v

def uniform (b : X) (w : W) : ℂ :=
  (∫ r in Icc (-1:ℝ) 1, Complex.exp (w (r • b))) / 2

def sigma (J : Set (X × X)) (m c : X) (w : W) (s : ℝ) : ℂ :=
  s * phaseMean J m (-c) w s

private def weight (m : X) (s : ℝ) (p : X × X) := Real.exp ⟪s • m,p.1⟫

private theorem bare (k : IsCompact J) (hd : Body (Prod.fst '' J)) (m : X) (s : ℝ) :
    (∫ p in J ×ˢ Icc (-1:ℝ) 1, weight m s p.1) =
      2 * laplace (Prod.fst '' J) (s • m) * areaMean J m s := by
  let D := Prod.fst '' J
  have cw : Continuous (fun x : X => Real.exp ⟪s • m,x⟫) :=
    Real.continuous_exp.comp (innerSL ℝ (s • m)).continuous
  have cf : Continuous (fun _ : X × X => (1:ℝ)) := continuous_const
  have id : (∫ p in J, weight m s p) =
      ∫ x in D, Real.exp ⟪s • m,x⟫ * volume.real (sliceAt J x) := by
    simpa only [weight,fibreIntegral,setIntegral_const,smul_eq_mul,mul_one] using
      fibreIntegral_fubini k cf cw
  have prod := setIntegral_prod_mul (μ := volume) (ν := volume)
    (weight m s) (fun _ : ℝ => (1:ℝ)) J (Icc (-1:ℝ) 1)
  simp only [mul_one,setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le (by norm_num :
    (-1:ℝ) ≤ 1),id] at prod
  rw [Measure.volume_eq_prod,prod,areaMean,tiltedMean]
  have nz := (hd.laplace_pos (s • m)).ne'
  unfold D
  field_simp
  ring

private theorem complex_product (hd : Body (Prod.fst '' J)) (m c d e : X) (s : ℝ) (w : W) :
    (∫ p in J ×ˢ Icc (-1:ℝ) 1,
      (weight m s p.1:ℂ) * Complex.exp (w (sumAt c d p-e))) =
      (2 * (laplace (Prod.fst '' J) (s • m) : ℂ)) *
        (Complex.exp (-(w e)) * (phaseMean J m (-c) w s * uniform d w)) := by
  let F (z : X × X) := Real.exp ⟪s • m,z.1⟫ • Complex.exp (w (z.2 + -c))
  let G (t : ℝ) := Complex.exp (w (t • d))
  have eq (p : P) : (weight m s p.1:ℂ) * Complex.exp (w (sumAt c d p-e)) =
      Complex.exp (-(w e)) * (F p.1 * G p.2) := by
    rw [map_sub]
    simp only [weight,F,G,Complex.real_smul,sumAt,map_add,sub_eq_add_neg,Complex.exp_add]
    ring
  simp_rw [eq]
  rw [Measure.volume_eq_prod,integral_const_mul,setIntegral_prod_mul]
  unfold phaseMean uniform
  rw [Complex.real_smul,Complex.ofReal_inv]
  change Complex.exp (-(w e)) * ((∫ z in J, F z) * (∫ t in Icc (-1:ℝ) 1, G t)) = _
  have nz := Complex.ofReal_ne_zero.mpr (hd.laplace_pos (s • m)).ne'
  change _ = (2 * (laplace (Prod.fst '' J) (s • m) : ℂ)) *
    (Complex.exp (-(w e)) * (((laplace (Prod.fst '' J) (s • m) : ℂ))⁻¹ *
    (∫ z in J, F z) * ((∫ t in Icc (-1:ℝ) 1, G t) / 2)))
  field_simp

private theorem tested (k : IsCompact J) (hd : Body (Prod.fst '' J))
    (m c d e u v : X) (s t : ℝ) :
    (∫ p in J ×ˢ Icc (-1:ℝ) 1, weight m s p.1 *
      (Real.exp (t*(⟪u,sumAt c d p⟫-⟪u,e⟫)) * Real.cos ⟪v,sumAt c d p-e⟫)) =
    2 * laplace (Prod.fst '' J) (s • m) *
      (Complex.exp (-(frequency u v t e)) *
        (phaseMean J m (-c) (frequency u v t) s * uniform d (frequency u v t))).re := by
  let w := frequency u v t
  let H (p : P) := (weight m s p.1 : ℂ) * Complex.exp (w (sumAt c d p-e))
  have ch : Continuous H := by unfold H weight sumAt; fun_prop
  have int : IntegrableOn H (J ×ˢ Icc (-1:ℝ) 1) :=
    ch.continuousOn.integrableOn_compact (k.prod isCompact_Icc)
  have link := Complex.reCLM.integral_comp_comm int
  change (∫ p in J ×ˢ Icc (-1:ℝ) 1, (H p).re) = (∫ p in J ×ˢ Icc (-1:ℝ) 1, H p).re at link
  have val (p : P) : (H p).re = weight m s p.1 *
      (Real.exp (t*(⟪u,sumAt c d p⟫-⟪u,e⟫)) * Real.cos ⟪v,sumAt c d p-e⟫) := by
    have form : w (sumAt c d p-e) =
        (t:ℂ) * (⟪u,sumAt c d p-e⟫:ℂ) + Complex.I * (⟪v,sumAt c d p-e⟫:ℂ) := rfl
    unfold H
    rw [form]
    simp [Complex.exp_re,inner_sub_right]
  simp_rw [val] at link
  refine link.trans ?_
  unfold H
  rw [complex_product hd]
  simp [w]

/-- A fixed sufficiently large real tilt makes the dephased product
strictly positive in the limit, uniformly in the first tilt. -/
theorem RodContact.positive {z z' : X}
    (hit : RodContact J m y c b) (k : IsCompact J) (cv : Convex ℝ J)
    (hd : Body (Prod.fst '' J)) (full : (interior J).Nonempty)
    (first : Tip u b z) (second : Tip u d z') (v : X) :
    ∀ᶠ t : ℝ in atTop, ∃ l > (0:ℝ), ∀ᶠ s : ℝ in atTop,
      l ≤ (Complex.exp (-(frequency u v t (z+z'))) *
        (sigma J m c (frequency u v t) s * uniform d (frequency u v t))).re := by
  obtain ⟨⟨a,x⟩,hx⟩ := full
  have ha : a ∈ Prod.fst '' J := ⟨_,interior_subset hx,rfl⟩
  have openSlice : (interior (sliceAt J a)).Nonempty := by
    refine ⟨x,mem_interior_iff_mem_nhds.mpr ?_⟩
    exact (continuous_const.prodMk continuous_id).continuousAt
      (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨M,pm,mass⟩ := single_contact hd k cv (by simp : Module.finrank ℝ X = 2)
    hit.mem hit.top hit.two ha openSlice
  obtain ⟨p,hp,atp,top,peak⟩ := hit.extreme first second
  let f : P →L[ℝ] ℝ := ((innerSL ℝ m).comp (ContinuousLinearMap.fst ℝ X X)).comp
    (ContinuousLinearMap.fst ℝ (X × X) ℝ)
  let g (r : P) := ⟪u,sumAt c d r⟫
  let q (r : P) := Real.cos ⟪v,sumAt c d r-(z+z')⟫
  have cg : Continuous g := by unfold g sumAt; fun_prop
  have cq : Continuous q := by unfold q sumAt; fun_prop
  have : (volume : Measure (X × X)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have : (volume : Measure P).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have choose := lower (f := f) (k.prod isCompact_Icc) (cv.prod (convex_Icc _ _)) hp
    cg cq (by simp [q,atp]) (fun _ _ => Real.neg_one_le_cos _) top (by
      intro r hr eq hi
      simp only [g,atp] at hi
      simp [q,peak r hr eq hi])
  filter_upwards [choose] with t data
  obtain ⟨C,pc,late⟩ := data
  refine ⟨C*M,mul_pos pc pm,?_⟩
  filter_upwards [late,eventually_ge_atTop (2:ℝ)] with s h hs
  have eq (r : P) : Real.exp (s*f r) = weight m s r.1 := by
    rw [weight,real_inner_smul_left]; rfl
  simp_rw [eq,g,atp,q] at h
  rw [bare k hd,tested k hd,mul_left_comm C] at h
  have bd := (mul_le_mul_iff_right₀ (mul_pos (by norm_num) (hd.laplace_pos _))).mp h
  refine (mul_le_mul_of_nonneg_left (mass s hs) pc.le).trans ?_
  rw [mul_left_comm]
  apply le_trans (mul_le_mul_of_nonneg_left bd (show 0 ≤ s by linarith))
  unfold sigma
  rw [mul_assoc (s:ℂ),mul_left_comm _ (s:ℂ),Complex.re_ofReal_mul]

end Matheron.Boundary.Endpoint
