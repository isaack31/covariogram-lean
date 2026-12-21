import NormalSector

/-! The two surface measures in a common real slope coordinate. -/
open Set MeasureTheory Metric Filter Matheron.Surface
open scoped ENNReal Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.Contact.Facet
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Axes" => OrthonormalBasis (Fin 2) ℝ X

def sectorBand (b : Axes) := {v : X | 0 < ⟪b 0,v⟫}
def chartMass (μ : Measure X) (b : Axes) := (μ.restrict (sectorBand b)).map (tilt b)
def rearMass (μ : Measure X) (b : Axes) := chartMass (μ.map (fun x => -x)) b

theorem tilt_measurable (b : Axes) : Measurable (tilt b) :=
  (continuous_const.inner continuous_id).measurable.div
    (continuous_const.inner continuous_id).measurable

instance (μ : Measure X) [IsFiniteMeasure μ] (b : Axes) : IsFiniteMeasure (chartMass μ b) := by
  unfold chartMass
  infer_instance

instance (μ : Measure X) [IsFiniteMeasure μ] (b : Axes) : IsFiniteMeasure (rearMass μ b) := by
  unfold rearMass
  infer_instance


variable {D : Set X} {hD : Body D} {b : Axes}
    {G : AngularPatch (surface (body hD))} {θ : ℝ≥0∞}

/-- In the positive half-plane a slope determines a unique unit normal. -/
private theorem unit_of_same_tilt {x y : X} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (px : 0 < ⟪b 0,x⟫) (py : 0 < ⟪b 0,y⟫) (e : tilt b x = tilt b y) : x = y := by
  have a := tilt_axis b x px
  have c := tilt_axis b y py
  rw [e] at a
  have u := congrArg norm a
  have v := congrArg norm c
  rw [norm_smul,Real.norm_of_nonneg px.le,hx] at u
  rw [norm_smul,Real.norm_of_nonneg py.le,hy] at v
  have same := (eq_inv_of_mul_eq_one_left u).trans (eq_inv_of_mul_eq_one_left v).symm
  rw [same] at a
  exact a.symm.trans c

private theorem surface_eq_on_unit (hd : Body D) {A S : Set X}
    (ma : MeasurableSet A) (ms : MeasurableSet S)
    (e : ∀ x : X, ‖x‖ = 1 → (x ∈ A ↔ x ∈ S)) :
    surface (body hd) A = surface (body hd) S := by
  have pre : (fun x : ↥(sphere (0:X) 1) => x.val) ⁻¹' A =
      (fun x : ↥(sphere (0:X) 1) => x.val) ⁻¹' S :=
    Set.ext fun x => e x.val (mem_sphere_zero_iff_norm.mp x.property)
  rw [surface,Measure.map_apply measurable_subtype_coe ma,
    Measure.map_apply measurable_subtype_coe ms,pre]

/-- The two projected masses on the selected slopes are exactly the
surface masses of the corresponding starting normals and their negatives. -/
theorem DeficitOn.chart_apply (d : DeficitOn hD b G θ) (mt : Measurable (tilt b))
    {T : Set ℝ} (sub : T ⊆ tilt b '' G.start) (m : MeasurableSet T) :
    let μ := surface (body hD)
    let S := (tilt b ⁻¹' T) ∩ G.start
    chartMass μ b T = μ S ∧ rearMass μ b T = μ (-S) := by
  obtain ⟨_,_,unit,reg,_⟩ := d
  let μ := surface (body hD)
  let A := (tilt b ⁻¹' T) ∩ sectorBand b
  let S := (tilt b ⁻¹' T) ∩ G.start
  have pos (x : X) (hx : x ∈ G.start) : 0 < ⟪b 0,x⟫ :=
    lt_of_lt_of_le (by norm_num) (reg x (G.sub hx)).1
  have mp := m.preimage mt
  have mb : MeasurableSet (sectorBand b) :=
    (isOpen_lt continuous_const (continuous_const.inner continuous_id)).measurableSet
  have ma : MeasurableSet A := mp.inter mb
  have ms : MeasurableSet S := mp.inter G.compact.measurableSet
  have same (x : X) (hx : ‖x‖ = 1) : x ∈ A ↔ x ∈ S := by
    constructor
    · intro h
      obtain ⟨y,hy,eq⟩ := sub h.1
      have yx : y = x := unit_of_same_tilt (b := b)
        (mem_sphere_zero_iff_norm.mp (unit (G.sub hy))) hx (pos y hy) h.2 eq
      exact ⟨h.1,yx ▸ hy⟩
    exact fun h => ⟨h.1,pos x h.2⟩
  have apply_mass (ν : Measure X) : chartMass ν b T = ν A := by
    rw [chartMass,Measure.map_apply mt m,Measure.restrict_apply mp]
  have neg : (μ.map (fun x => -x)) A = μ (-A) :=
    Measure.map_apply continuous_neg.measurable ma
  exact ⟨(apply_mass μ).trans (surface_eq_on_unit hD ma ms same),
    (apply_mass (μ.map (fun x => -x))).trans (neg.trans
      (surface_eq_on_unit hD ma.neg ms.neg fun x hx => same (-x) (by rwa [norm_neg])))⟩

theorem DeficitOn.chart_transfer (d : DeficitOn hD b G θ) (mt : Measurable (tilt b)) :
    let μ := surface (body hD)
    let C := tilt b '' G.start
    MeasurableSet C ∧
      (∀ T ⊆ C, MeasurableSet T → rearMass μ b T ≤ θ * chartMass μ b T) ∧
      ∀ t ∈ C, chartMass μ b {t} = 0 ∧ rearMass μ b {t} = 0 := by
  let μ := surface (body hD)
  let C := tilt b '' G.start
  have data := d
  obtain ⟨axis,_,_,_,_,compare⟩ := data
  have mc : MeasurableSet C := by
    unfold C
    rw [← axis]
    exact (G.compact.image_of_continuousOn G.cont).measurableSet
  have bound (T : Set ℝ) (sub : T ⊆ C) (m : MeasurableSet T) :
      rearMass μ b T ≤ θ * chartMass μ b T := by
    obtain ⟨front,rear⟩ := d.chart_apply mt sub m
    rw [rear,front]
    exact compare ((tilt b ⁻¹' T) ∩ G.start) (inter_subset_right.trans G.sub)
      ((m.preimage mt).inter G.compact.measurableSet)
  refine ⟨mc,bound,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have sub : {tilt b x} ⊆ C := singleton_subset_iff.mpr (mem_image_of_mem _ hx)
  have m := measurableSet_singleton (tilt b x)
  have zero : chartMass μ b {tilt b x} = 0 := by
    rw [(d.chart_apply mt sub m).1]
    apply measure_mono_null _ (G.atom x hx)
    intro y hy
    have eq : tilt b y = tilt b x := hy.1
    have h := (G.chart y (G.sub hy.2) x (G.sub hx)).1
    rw [axis,eq,sub_self,abs_zero] at h
    exact dist_le_zero.mp h
  have r := bound _ sub m
  rw [zero,mul_zero] at r
  exact ⟨zero,nonpos_iff_eq_zero.mp r⟩

theorem DeficitOn.lift_ae (d : DeficitOn hD b G θ) {P : ℝ → Prop}
    (h : ∀ᵐ t ∂(chartMass (surface (body hD)) b).restrict (tilt b '' G.start), P t) :
    ∀ᵐ n ∂(surface (body hD)).restrict G.start, P (tilt b n) := by
  have mt := tilt_measurable b
  have m := (d.chart_transfer mt).1
  have hs := (ae_restrict_iff' m).mp h
  have hh := ae_of_ae_map (tilt_measurable b).aemeasurable hs
  have sub : G.start ⊆ sectorBand b := by
    intro x hx
    exact lt_of_lt_of_le (show (0:ℝ) < 7/8 by norm_num) (d.2.2.2.1 x (G.sub hx)).1
  filter_upwards [ae_restrict_mem G.compact.measurableSet,
    ae_mono (Measure.restrict_mono sub le_rfl) hh] with n hn good
  exact good (mem_image_of_mem _ hn)

end Matheron.Contact.Facet
