import FourSums

/-! A planar factor of fixed positive area transfers the exposed
section limit from dimension 2+4 to dimension 2+2. Its volume and the
Jacobian cancel before taking the limit. -/
open Set MeasureTheory Filter Matheron.Contact Matheron.Liu
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Boundary
namespace PlanePeak
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "Frame" => (Y ≃L[ℝ] (X × X))
variable {J : Set (X × X)} {B T : Set X}

private theorem transform {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] {K : Set (X × Z)}
    (k : IsCompact K) (u : X) (w : Z →L[ℝ] ℂ) (t : ℝ) :
    Fibre.laplace K (jointAxis u w t) =
    ∫ x in Prod.fst '' K, (Real.exp ⟪t • u,x⟫ : ℂ) * Fibre.laplace (sec4 K x) w := by
  have cf := w.continuous.cexp.comp (@continuous_snd X Z _ _)
  have cw : Continuous (fun z : X => (Real.exp ⟪t • u,z⟫ : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (innerSL ℝ (t • u)).continuous)
  refine Eq.trans ?_ (fibreIntegral_fubini k cf cw)
  unfold Fibre.laplace
  apply integral_congr_ae
  filter_upwards with z
  change Complex.exp ((⟪t • u,z.1⟫ : ℂ) + w z.2) =
    (Real.exp ⟪t • u,z.1⟫ : ℂ) * Complex.exp (w z.2)
  rw [Complex.ofReal_exp,Complex.exp_add]

private def pad (e : Frame) : ((X × X) × X) ≃L[ℝ] (X × Y) :=
  (ContinuousLinearEquiv.prodAssoc ℝ X X X).trans
    ((ContinuousLinearEquiv.refl ℝ X).prodCongr e.symm)

private theorem padded_base (e : Frame) (J : Set (X × X)) (b : B.Nonempty) :
    Prod.fst '' (pad e '' (J ×ˢ B)) = Prod.fst '' J := by
  obtain ⟨y,hy⟩ := b
  ext x
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨_,hz.1,rfl⟩
  rintro ⟨z,hz,rfl⟩
  exact ⟨_,⟨(z,y),⟨hz,hy⟩,rfl⟩,rfl⟩

private theorem padded_slice (e : Frame) (J : Set (X × X)) (B : Set X) (x : X) :
    e '' sec4 (pad e '' (J ×ˢ B)) x = sec4 J x ×ˢ B := by
  ext y
  constructor
  · rintro ⟨v,⟨⟨⟨p,q⟩,r⟩,⟨hp,hr⟩,eq⟩,rfl⟩
    change (p,e.symm (q,r)) = (x,v) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rw [e.apply_symm_apply]
    exact ⟨hp,hr⟩
  intro hy
  exact ⟨e.symm y,⟨((x,y.1),y.2),⟨hy.1,hy.2⟩,rfl⟩,e.apply_symm_apply _⟩

private theorem prod_transform (T B : Set X) (w : X →L[ℝ] ℂ) :
    Fibre.laplace (T ×ˢ B) (w.comp (ContinuousLinearMap.fst ℝ X X)) =
      (volume.real B : ℂ) * Fibre.laplace T w := by
  unfold Fibre.laplace
  rw [Measure.volume_eq_prod,← Measure.prod_restrict]
  have h := integral_prod_mul (μ := volume.restrict T) (ν := volume.restrict B)
    (fun z => Complex.exp (w z)) (fun _ => 1)
  simp only [mul_one,setIntegral_const,Complex.real_smul] at h
  exact h.trans (mul_comm _ _)

theorem limit (e : Frame) (k : IsCompact J) (v : Convex ℝ J) (d : Body (Prod.fst '' J)) :
    ∀ᶠ r in residual ℝ, ∀ b : ℝ, b ≠ 0 →
      let u := b • (unit2 0 + r • unit2 1)
      ∀ x, strictPeak J u x → ∀ w : X →L[ℝ] ℂ,
        Tendsto (fun t => Fibre.laplace J (jointAxis u w t) /
          (laplace (Prod.fst '' J) (t • u) : ℂ)) atTop (𝓝 (Fibre.laplace (sec4 J x) w)) := by
  let D := Prod.fst '' J
  let K := pad e '' (J ×ˢ D)
  have base : Prod.fst '' K = D := padded_base e J (d.full.mono interior_subset)
  have kd : Body (Prod.fst '' K) := by rw [base]; exact d
  have ck : IsCompact K := (k.prod d.compact).image (pad e).continuous
  have cv : Convex ℝ K := (v.prod d.convex).linear_image (pad e).toLinearEquiv.toLinearMap
  let : (volume : Measure (X × X)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨c,nz,map⟩ := Fibre.linear_laplace e
  let a := c * (volume.real D : ℂ)
  have ne : a ≠ 0 := mul_ne_zero nz (Complex.ofReal_ne_zero.mpr (vol_pos d).ne')
  filter_upwards [peak_limit ck cv kd] with r hr b nb u x hx w
  let q := w.comp (ContinuousLinearMap.fst ℝ X X)
  let W := q.comp e.toContinuousLinearMap
  have sect (y : X) : Fibre.laplace (sec4 K y) W = a * Fibre.laplace (sec4 J y) w := by
    refine (map (sec4_compact ck y) q).trans ?_
    rw [show e '' sec4 K y = sec4 J y ×ˢ D from padded_slice e J D y]
    unfold q a
    rw [prod_transform,mul_assoc]
  have pk : strictPeak K u x := by unfold strictPeak; rw [base]; exact hx
  have t := hr b nb x pk W
  rw [sect,base] at t
  have div := t.const_mul a⁻¹
  rw [inv_mul_cancel_left₀ ne] at div
  refine div.congr (fun t => ?_)
  rw [transform ck,transform k,base]
  simp_rw [sect,← mul_left_comm a,integral_const_mul,← mul_div_assoc,inv_mul_cancel_left₀ ne]
  rfl

end PlanePeak
end Matheron.Boundary
