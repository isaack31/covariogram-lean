import Minkowski
import PaperLib.Geometry.Convex.HausdorffBoundary
import PaperLib.Geometry.Convex.LpMinkowski.SurfaceArea

open TauCeti MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal Pointwise
noncomputable section
namespace Matheron.Surface
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "S" => sphere (0 : V) 1
local notation "P" => V × ℝ
variable {K : Set (EuclideanSpace ℝ (Fin n))}


open Convex

/-- Spherical coordinates of the Euclidean area element. -/
def polarLaw (L : Set V) : Measure S :=
  (volume : Measure V).toSphere.withDensity fun u =>
    ENNReal.ofReal (radialFun L u.val ^ (n - 1) / radialCosAngle L u)

/-- Simultaneous parametrization of boundary points and outer normals.
The map to normals can identify whole faces. -/
structure BoundaryFrame (hK : Body K) where
  law : Measure S
  finite : IsFiniteMeasure law
  normal : S → S
  meas : Measurable normal
  point : C(S,V)
  centre : V
  zero : (0 : V) ∈ interior ((-centre +ᵥ body hK : ConvexBody V) : Set V)
  polar : law = polarLaw ((-centre +ᵥ body hK : ConvexBody V) : Set V)
  chart : ∀ u, point u = centre +
    radialBoundaryMap ((-centre +ᵥ body hK : ConvexBody V) : Set V) u
  inside : ∀ u, point u ∈ K
  image : law.map normal = ConvexBody.areaMeasure (n - 1) (body hK)
  area : 2 ≤ n → law.map point = (μHE[n - 1] : Measure V).restrict (frontier K)
  regular : ∀ᵐ u ∂law, ∀ v : V, ‖v‖ = 1 →
    (∀ y ∈ K, ⟪v,y⟫ ≤ ⟪v,point u⟫) → v = (normal u).val
  contact : ∀ᵐ u ∂law, ⟪point u,(normal u).val⟫ = hK.support 0 (normal u).val

attribute [instance] BoundaryFrame.finite

theorem measure_pull_density {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (hf : Measurable f) {g : β → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity (g ∘ f)).map f = (μ.map f).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    setLIntegral_map hs hg hf]
  rfl

theorem radial_normal_law (hn : 1 ≤ n) (B : ConvexBody V)
    (h0 : (0 : V) ∈ interior (B : Set V)) :
    ∃ (μ : Measure S) (N : S → S), Measurable N ∧
      μ.map N = ConvexBody.areaMeasure (n - 1) B ∧
      N =ᵐ[μ] radialGaussMap B ∧ μ = polarLaw (B : Set V) := by
  let N := (aemeasurable_radialGaussMap B h0).mk (radialGaussMap B)
  have mn : Measurable N := (aemeasurable_radialGaussMap B h0).measurable_mk
  let g := fun u : S => ENNReal.ofReal (B.innerSupportFun u.val ^ (-(1:ℝ)))
  have mg : Measurable g := ((continuous_innerSupportFun_sphere B).measurable.pow_const
    (-(1:ℝ))).ennreal_ofReal
  let q := (Module.finrank ℝ V : ℝ)
  let d := fun u : S => ENNReal.ofReal
    (q⁻¹ * (radialFun (B : Set V) u.val ^ q *
      radialFun (closedBall (0:V) 1) u.val ^ (q-q)))
  let σ := (volume : Measure V).toSphere
  let μ := (Module.finrank ℝ V : ℝ≥0∞) • ((σ.withDensity d).withDensity (g ∘ N))
  have ac : μ ≪ σ := Measure.smul_absolutelyContinuous.trans
    ((withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous _ _))
  refine ⟨μ,N,mn,?_,?_,?_⟩
  · rw [← lpSurfaceAreaMeasure_one_eq_areaMeasure hn B h0, lpSurfaceAreaMeasure_def,
      lpDualCurvatureMeasure_def, dualCurvatureMeasure_def _ B h0]
    unfold μ
    rw [Measure.map_smul _ mn.aemeasurable, measure_pull_density _ mn mg]
  · exact (aemeasurable_radialGaussMap B h0).ae_eq_mk.symm.filter_mono ac.ae_le
  · unfold polarLaw
    obtain ⟨_,lip⟩ := lipschitzWith_radialFun_on_sphere B.isCompact B.convex h0
    have md : Measurable d := by
      simp only [d, sub_self, Real.rpow_zero, mul_one]
      exact (measurable_const.mul (lip.continuous.measurable.pow_const q)).ennreal_ofReal
    unfold μ
    rw [← withDensity_mul σ md (mg.comp mn), ← withDensity_smul _ (md.mul (mg.comp mn))]
    apply withDensity_congr_ae
    filter_upwards [ae_differentiableAt_radialExt B.isCompact B.convex h0,
      (aemeasurable_radialGaussMap B h0).ae_eq_mk.symm] with u hu eu
    let v := (N u).val
    have nor : B.IsOuterNormal (radialBoundaryMap (B : Set V) u) v := by
      change N u = radialGaussMap B u at eu
      unfold v; rw [eu]; exact isOuterNormal_radialGaussMap B h0 u
    have angle := radialCosAngle_eq_inner_of_support B.isCompact h0 hu
      (norm_eq_of_mem_sphere (N u)) (fun y hy => by
        rw [real_inner_comm, inner_sub_right]; exact sub_nonpos.mpr (nor.inner_le hy))
    have cont : B.innerSupportFun v =
        radialFun (B : Set V) u.val * radialCosAngle (B : Set V) u := by
      rw [angle, ← real_inner_smul_left]
      change B.innerSupportFun v = ⟪radialBoundaryMap (B : Set V) u,v⟫
      refine le_antisymm ?_ (B.inner_le_innerSupportFun _ nor.mem)
      obtain ⟨y,hy,ey⟩ := B.exists_mem_inner_eq_innerSupportFun v
      rw [← ey, real_inner_comm]; nth_rw 2 [real_inner_comm]; exact nor.inner_le hy
    have hr := radialFun_pos_of_zero_mem_interior B.isCompact h0 (ne_zero_of_mem_unit_sphere u)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, d, q, finrank_euclideanSpace_fin,
      sub_self, Real.rpow_zero, mul_one, Real.rpow_natCast, Function.comp_apply,
      g, Real.rpow_neg_one]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hn0.le, cont]
    congr 1
    have step (x : ℝ) : x ^ n = x ^ (n - 1) * x := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [step]
    have hc := radialCosAngle_pos B.isCompact h0 u
    field_simp

theorem boundary_frame (hn : 1 ≤ n) (hK : Body K) : Nonempty (BoundaryFrame hK) := by
  obtain ⟨c,hc⟩ := hK.full
  let B := (-c) +ᵥ body hK
  have h0 : (0 : V) ∈ interior (B : Set V) := by
    rw [show B = -c +ᵥ body hK from rfl, ConvexBody.coe_vadd, interior_vadd]
    change (0 : V) ∈ -c +ᵥ interior K
    simpa using (show -c +ᵥ c ∈ -c +ᵥ interior K from vadd_mem_vadd_set hc)
  obtain ⟨μ,N,mn,eq,ae,polar⟩ := radial_normal_law hn B h0
  have ac : μ ≪ (volume : Measure V).toSphere := by
    rw [polar]; exact withDensity_absolutelyContinuous _ _
  have im : μ.map N = ConvexBody.areaMeasure (n-1) (body hK) :=
    eq.trans (ConvexBody.areaMeasure_vadd _ _ _)
  have fi : IsFiniteMeasure μ := (Measure.isFiniteMeasure_map_iff mn.aemeasurable).mp (by
    rw [im]; infer_instance)
  obtain ⟨_,lip⟩ := lipschitzWith_radialBoundaryMap B.isCompact B.convex h0
  refine ⟨μ,fi,N,mn,⟨fun u => c + radialBoundaryMap (B : Set V) u,
    continuous_const.add lip.continuous⟩,c,h0,polar,fun _ => rfl,?_,im,?_,?_,?_⟩
  · intro u
    have sub (p : V) (hp : p ∈ (B : Set V)) : c + p ∈ K := by
      rw [show B = -c +ᵥ body hK from rfl, ConvexBody.coe_vadd] at hp
      obtain ⟨v,hv,he⟩ := hp
      change -c + v = p at he
      rw [← he, add_neg_cancel_left]
      exact hv
    exact sub _ (isOuterNormal_radialGaussMap B h0 u).mem
  · intro hn'
    have hm : Measurable (fun x : V => c + x) := measurable_const.add measurable_id
    change μ.map ((fun x : V => c + x) ∘ radialBoundaryMap (B : Set V)) = _
    have surf : μ.map (radialBoundaryMap (B : Set V)) =
        (μHE[n-1] : Measure V).restrict (frontier (B : Set V)) := by
      rw [polar,euclideanHausdorffMeasure_restrict_frontier_eq_map_radial hn' B.isCompact B.convex h0]
      rfl
    rw [← Measure.map_map hm lip.continuous.measurable, surf]
    have pre : frontier (B : Set V) = (fun x : V => c + x) ⁻¹' frontier K := by
      change _ = (Homeomorph.addLeft c) ⁻¹' frontier K
      rw [Homeomorph.preimage_frontier]
      congr 1
      rw [show B = -c +ᵥ body hK from rfl, ConvexBody.coe_vadd]
      ext x
      change x ∈ -c +ᵥ K ↔ c + x ∈ K
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
      · intro hx
        exact ⟨c + x, hx, neg_add_cancel_left c x⟩
    rw [pre, ← Measure.restrict_map hm isClosed_frontier.measurableSet,
      Measure.IsAddLeftInvariant.map_add_left_eq_self]
  · filter_upwards [ae,(ae_existsUnique_isOuterNormal_radialBoundaryMap B h0).filter_mono
      ac.ae_le] with u hu uniq
    intro v hv bd
    rw [hu]
    have nor := isOuterNormal_radialGaussMap B h0 u
    have supp : B.IsOuterNormal (radialBoundaryMap (B : Set V) u) v := by
      refine ⟨nor.1,hv,fun y hy => ?_⟩
      have inside : c + y ∈ K := by
        rw [show B = -c +ᵥ body hK from rfl, ConvexBody.coe_vadd] at hy
        obtain ⟨z,hz,rfl⟩ := hy
        change z ∈ K at hz
        simpa using hz
      have m := bd _ inside
      change ⟪v,c + y⟫ ≤ ⟪v,c + radialBoundaryMap (B : Set V) u⟫ at m
      simpa only [inner_add_right,add_le_add_iff_left] using m
    exact congrArg Subtype.val (uniq.unique (y₁ := ⟨v,mem_sphere_zero_iff_norm.mpr hv⟩)
      (y₂ := radialGaussMap B u) supp nor)
  · filter_upwards [ae] with u hu
    let v := (N u).val
    have nor : B.IsOuterNormal (radialBoundaryMap (B : Set V) u) v := by
      unfold v; rw [hu]; exact isOuterNormal_radialGaussMap B h0 u
    have q : ⟪radialBoundaryMap (B : Set V) u,v⟫ = B.innerSupportFun v := by
      refine le_antisymm (B.inner_le_innerSupportFun _ nor.mem) ?_
      obtain ⟨y,hy,ey⟩ := B.exists_mem_inner_eq_innerSupportFun v
      rw [← ey, real_inner_comm]; nth_rw 2 [real_inner_comm]; exact nor.inner_le hy
    have p : hK.support 0 v = (body hK).innerSupportFun v := by
      change supportValue K 0 v = sSup ((fun x => ⟪x,v⟫) '' K)
      simp only [supportValue,sub_zero,real_inner_comm v]
    change ⟪c + radialBoundaryMap (B : Set V) u,v⟫ = hK.support 0 v
    rw [inner_add_left, q, p, show B = -c +ᵥ body hK from rfl,
      ConvexBody.innerSupportFun_vadd,inner_neg_left,add_neg_cancel_left]

end Matheron.Surface
