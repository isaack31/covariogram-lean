import RodCharts
import FourSums

/-! Marginal limits for two reflected bodies. Both transforms use
the same Jacobian and the same base marginal. -/
open Set Filter MeasureTheory Matheron.Contact Matheron.Liu Matheron.Boundary Matheron.Mean
open scoped Topology Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.DoubleTilt
local notation "X₂" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E →L[ℝ] ℂ)
local notation "W" => ((X₂ × X₂) →L[ℝ] ℂ)
local notation "Coords" => ((X₂ × X₂) × X₂)
local notation "Iso" => (Y ≃L[ℝ] (X₂ × X₂))
variable {φ : E ≃L[ℝ] Coords} {K L P Q : Set E} {p q : E}
    {f g : V → ℂ} {I J : Set (X₂ × X₂)} {F : Family I} {G : Family J}

namespace Peaks

def pack (e : Iso) : Coords ≃L[ℝ] (X₂ × Y) :=
  (ContinuousLinearEquiv.prodAssoc ℝ X₂ X₂ X₂).trans
    ((ContinuousLinearEquiv.refl ℝ X₂).prodCongr e.symm)

def block (e : Iso) (I J : Set (X₂ × X₂)) := pack e '' jointBody I J

theorem packed_chart (e : Iso) (ch : Chart K I J φ p) :
    block e I J = (fun z => z - (φ.trans (pack e)) p) '' ((φ.trans (pack e)) '' K) := by
  rw [block,ch,image_image,image_image,image_image]
  simp only [map_sub,ContinuousLinearEquiv.trans_apply]

theorem projected (e : Iso) (I : Set (X₂ × X₂)) (j : J.Nonempty) :
    Prod.fst '' block e I J = base I := by
  obtain ⟨y,hy⟩ := j
  ext x
  constructor
  · rintro ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,rfl⟩
    exact ⟨_,hz.1,rfl⟩
  rintro ⟨z,hz,rfl⟩
  exact ⟨_,⟨_,⟨(z,y),⟨hz,hy⟩,rfl⟩,rfl⟩,rfl⟩

theorem peak_set (e : Iso) (ch : Chart K I J φ p) (hK : Body K)
    (di : Body (base I)) (j : J.Nonempty) :
    ∀ᶠ s in residual ℝ, ∀ b : Sign, ∀ x ∈ base I, supportsAt (base I) x ((b:ℝ) • ray s) →
      (∀ y ∈ base I, supportsAt (base I) y ((b:ℝ) • ray s) → y = x) →
      ∀ w : Y →L[ℝ] ℂ, Tendsto (fun t => Fibre.laplace (block e I J) (jointAxis ((b:ℝ) • ray s) w t) /
        (laplace (base I) (t • ((b:ℝ) • ray s)) : ℂ)) atTop
        (𝓝 (Fibre.laplace (sec4 (block e I J) x) w)) := by
  have k : IsCompact (block e I J) := by
    rw [packed_chart e ch]
    exact (hK.compact.image (φ.trans (pack e)).continuous).image (continuous_id.sub continuous_const)
  have v : Convex ℝ (block e I J) := by
    rw [packed_chart e ch]
    let χ := φ.trans (pack e)
    have h := (hK.convex.linear_image χ.toLinearEquiv.toLinearMap).translate (-χ p)
    simpa only [sub_eq_add_neg,add_comm] using! h
  have d : Body (Prod.fst '' block e I J) := by rwa [projected e I j]
  have z := peak_limit k v d
  simp only [projected e I j,strictPeak] at z
  filter_upwards [z] with s h b x hx sup uniq w
  apply h b b.ne x _ w
  refine ⟨hx,fun y hy le => uniq y hy ?_⟩
  exact fun a ha => (sup a ha).trans le

theorem at_section (e : Iso) (i : F.idx) :
    verticalSum J (F.sets i) = (fun z => z - (0,F.shift i)) ''
      (e '' sec4 (block e I J) (F.point i)) := by
  ext z
  rw [section_mem]
  constructor
  · intro h
    let t := (z.1,z.2+F.shift i)
    refine ⟨t,⟨e.symm t,⟨_,h,rfl⟩,e.apply_symm_apply _⟩,?_⟩
    simp [t]
  rintro ⟨_,⟨y,⟨⟨⟨a,b⟩,c⟩,h,he⟩,rfl⟩,rfl⟩
  change (a,e.symm (b,c)) = (F.point i,y) at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  simpa only [e.apply_symm_apply,Prod.fst_sub,Prod.snd_sub,sub_zero,sub_add_cancel] using h

def dual (φ : E ≃L[ℝ] Coords) (w : W) : V :=
  w.comp (((colMap φ).prod (fibreMap φ)).toContinuousLinearMap)

theorem pullback (e : Iso) (u : X₂) (w : W) (t : ℝ) :
    (jointAxis u (w.comp e.toContinuousLinearMap) t).comp
      (φ.trans (pack e)).toContinuousLinearMap = dual φ w + (t:ℂ) • axis (first φ u) := by
  ext1 z
  change (⟪t • u,(φ z).1.1⟫:ℂ) + w (e (e.symm ((φ z).1.2,(φ z).2))) =
    w ((φ z).1.2,(φ z).2) + (t:ℂ) * (⟪first φ u,z⟫:ℂ)
  rw [e.apply_symm_apply,first,ContinuousLinearMap.adjoint_inner_left,real_inner_smul_left,
    Complex.ofReal_mul,add_comm]
  rfl

def Marginal (K : Set E) (p : E) (φ : E ≃L[ℝ] Coords) (I : Set (X₂ × X₂))
    (u : X₂) (w : W) (t : ℝ) :=
  recentered (exponentialTransform K) p (dual φ w + (t:ℂ) • axis (first φ u)) /
    (laplace (base I) (t • u) : ℂ)

/-- The change of measure is fixed before choosing the body, sign,
exposed point or covector. Thus the same constant works for both charts. -/
theorem marginal_limits (φ : E ≃L[ℝ] Coords) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ {K : Set E} {I J : Set (X₂ × X₂)} {p : E},
      Body K → Chart K I J φ p → Body (base I) → J.Nonempty →
      ∀ᶠ s in residual ℝ, ∀ (F : Family I) (i : F.idx), F.slope i = s →
        ∀ w : W, Tendsto (Marginal K p φ I (normal i) w) atTop
          (𝓝 (c * Complex.exp (w (0,F.shift i)) * Fibre.laplace (verticalSum J (F.sets i)) w)) := by
  let : (volume : Measure (X₂ × X₂)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : (volume : Measure (X₂ × Y)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let e₀ : Y ≃ₗ[ℝ] (X₂ × X₂) := LinearEquiv.ofFinrankEq _ _ (by simp [Module.finrank_prod])
  let e := e₀.toContinuousLinearEquiv
  let χ := φ.trans (pack e)
  obtain ⟨a,na,mapχ⟩ := Fibre.linear_laplace χ
  obtain ⟨b,nb,mape⟩ := Fibre.linear_laplace e
  refine ⟨a*b,mul_ne_zero na nb,?_⟩
  intro K I J p hK ch di j
  have k : IsCompact (block e I J) := by
    rw [packed_chart e ch]
    exact (hK.compact.image χ.continuous).image (continuous_id.sub continuous_const)
  filter_upwards [peak_set e ch hK di j] with s h F i eq w
  subst s
  obtain ⟨hx,sup,uniq⟩ := F.exposed i
  have lim := (h i.2 (F.point i) hx sup uniq (w.comp e.toContinuousLinearMap)).const_mul a
  have value : a*b * Complex.exp (w (0,F.shift i)) * Fibre.laplace (verticalSum J (F.sets i)) w =
      a * Fibre.laplace (sec4 (block e I J) (F.point i)) (w.comp e.toContinuousLinearMap) := by
    have kc := sec4_compact k (F.point i)
    rw [at_section (F := F) e i,Fibre.translate_laplace (kc.image e.continuous),
      Complex.exp_neg]
    change _ = a * exponentialTransform (sec4 (block e I J) (F.point i)) (w.comp e.toContinuousLinearMap)
    rw [mape kc]
    field_simp
  rw [value]
  refine lim.congr' (Eventually.of_forall fun t => ?_)
  let v := jointAxis (normal i) (w.comp e.toContinuousLinearMap) t
  change a * (Fibre.laplace (block e I J) v / _) = Marginal K p φ I (normal i) w t
  rw [Marginal,← pullback e,recentered,mapχ hK.compact,packed_chart e ch,
    Fibre.translate_laplace (hK.compact.image χ.continuous)]
  change a * (Complex.exp (-(v (χ p))) * Fibre.laplace (χ '' K) v / _) =
    a * Fibre.laplace (χ '' K) v * Complex.exp (-(v (χ p))) / _
  ring_nf
  rfl

theorem reflected (k : IsCompact J) (i : F.idx) (w : W) :
    Fibre.laplace (verticalSum (-J) (F.sets i)) w =
      Fibre.laplace (verticalSum J (F.sets i)) (-w) := by
  let : (volume : Measure (X₂ × X₂)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have sym : -(LinearMap.inr ℝ X₂ X₂ '' F.sets i) = LinearMap.inr ℝ X₂ X₂ '' F.sets i := by
    rw [← Set.image_neg]
    exact congrArg (Set.image (LinearMap.inr ℝ X₂ X₂)) (F.symmetric i)
  have eq : verticalSum (-J) (F.sets i) = -verticalSum J (F.sets i) := by
    rw [verticalSum,verticalSum,neg_add,sym]
  have kc : IsCompact (verticalSum J (F.sets i)) :=
    k.add ((F.shape i).isCompact.image (LinearMap.inr ℝ X₂ X₂).continuous_of_finiteDimensional)
  let e₀ : Y ≃ₗ[ℝ] (X₂ × X₂) := LinearEquiv.ofFinrankEq _ _ (by simp [Module.finrank_prod])
  let e := e₀.toContinuousLinearEquiv
  obtain ⟨c,nz,ch⟩ := Fibre.linear_laplace e
  have ka := kc.image e.symm.continuous
  have h := neg_laplace ka (w.comp e.toContinuousLinearMap)
  change exponentialTransform (-(e.symm '' verticalSum J (F.sets i))) (w.comp e.toContinuousLinearMap) =
    exponentialTransform (e.symm '' verticalSum J (F.sets i)) ((-w).comp e.toContinuousLinearMap) at h
  rw [ch ka.neg,ch ka,Set.image_neg,e.image_symm_image] at h
  rw [eq]
  exact mul_left_cancel₀ nz h

end Peaks
end Matheron.DoubleTilt
