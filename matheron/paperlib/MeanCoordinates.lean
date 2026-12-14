import MeanFrame
import MeanReduction

open Set Metric MeasureTheory Module MeasureTheory.Measure
open scoped Pointwise NNReal
noncomputable section
namespace Matheron.Mean.Frame
open Fibre.Modes
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {K P Q : Set E₆} (c : Frame P Q)

theorem affine_volume {n : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasureSpace Y] [BorelSpace Y]
    [(volume : Measure Y).IsAddHaarMeasure]
    (e : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] Y) (s : Y) :
    ∃ d : ℝ, 0 < d ∧ ∀ {U : Set (EuclideanSpace ℝ (Fin n))}, IsCompact U →
      volume.real U = d * volume.real ((fun u => e u - s) '' U) := by
  let f := e.toContinuousLinearEquiv
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).map f
  let : μ.IsAddHaarMeasure := f.isAddHaarMeasure_map volume
  let a := μ.addHaarScalarFactor volume
  have hp : (0 : ℝ≥0) < a := addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  refine ⟨a,hp,?_⟩
  intro U k
  let g := fun x => x-s
  have l := k.image f.continuous
  have h := (measurePreserving_sub_right volume s).measureReal_preimage
    (l.image (show Continuous g from continuous_id.sub continuous_const)).measurableSet.nullMeasurableSet
  have i : Function.Injective g := fun _ _ he => sub_left_inj.mp he
  rw [Set.preimage_image_eq _ i] at h
  have m : μ.real (f '' U) = volume.real U := by
    change (volume.map f).real (f '' U) = _
    rw [measureReal_def,Measure.map_apply f.continuous.measurable l.measurableSet,
      Set.preimage_image_eq _ f.injective]
    rfl
  rw [show μ = a • (volume : Measure Y) from isAddLeftInvariant_eq_smul μ volume,
    measureReal_nnreal_smul_apply,h,image_image] at m
  exact m.symm

private theorem rows {U : Set E₆} {a b : Base}
    (gp : ∀ u ∈ U, c.q u = a) (fq : ∀ v ∈ Q, c.p v = b) (x y : Base) :
    slice ((fun u => c.chart u - ((b,a),0)) '' (U+Q)) (x,y) =
      slice (c.flat '' U) x + slice (c.swap.flat '' Q) y := by
  have add (u) (hu : u ∈ U) (v) (hv : v ∈ Q) :
      c.chart (u+v) - ((b,a),0) = ((c.p u,c.q v),c.z u+c.z v) := by
    rw [c.form]
    simp [map_add,fq _ hv,gp _ hu]
  ext w
  constructor
  · rintro ⟨_,⟨u,hu,v,hv,rfl⟩,h⟩
    change c.chart (u+v) - ((b,a),0) = ((x,y),w) at h
    rw [add _ hu _ hv,Prod.mk.injEq,Prod.mk.injEq] at h
    exact ⟨_,⟨u,hu,congrArg (fun t => (t,c.z u)) h.1.1⟩,
      _,⟨v,hv,congrArg (fun t => (t,c.z v)) h.1.2⟩,h.2⟩
  · rintro ⟨i,⟨u,hu,eu⟩,j,⟨v,hv,ev⟩,rfl⟩
    change (c.p u,c.z u) = (x,i) at eu
    change (c.q v,c.z v) = (y,j) at ev
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eu
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ev
    exact ⟨_,⟨u,hu,v,hv,rfl⟩,add _ hu _ hv⟩

/-- Add a test in the direction space of P. The same positive
Jacobian works for every test, including lower-dimensional ones. -/
theorem compress (hK : Body K) (sum : K = P+Q)
    (k : IsCompact P) (v : Convex ℝ P) (l : IsCompact Q)
    {B : Sheets} (b : B.panel = c.swap.flat '' Q) :
    ∃ d : ℝ, 0 < d ∧ ∀ {C : Set E₆}, IsCompact C → Convex ℝ C → C ⊆ directions P →
      volume.real (K+C) = d * (volume.real B.D *
        volume.real (grow (c.flat '' (P+C)) (B.mean : Set Plane)) +
        volume.real (c.p '' (P+C)) * B.offset) := by
  obtain ⟨u,hu⟩ := hK.full.mono interior_subset
  rw [sum] at hu
  obtain ⟨r,hr,s,hs,_⟩ := hu
  let : (volume : Measure Base).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : (volume : Measure (Base × Base)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : (volume : Measure Space).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨d,pos,h⟩ := affine_volume c.chart ((c.p s,c.q r),0)
  refine ⟨d,pos,?_⟩
  intro C kc vc inc
  have same (u) (hu : u ∈ P+C) : c.q u = c.q r := by
    obtain ⟨x,hx,y,hy,rfl⟩ := hu
    have e : y ∈ LinearMap.ker c.q := c.kq.symm ▸ inc hy
    rw [map_add,LinearMap.mem_ker.mp e,add_zero,c.same hr x hx]
  have right (u) (hu : u ∈ Q) : c.p u = c.p s := c.swap.same hs u hu
  have j := ((k.add kc).add l).image
    (c.chart.toLinearMap.continuous_of_finiteDimensional.sub
      (continuous_const (y := ((c.p s,c.q r),0))))
  have e := B.reduce ((k.add kc).image c.flat.continuous_of_finiteDimensional)
    ((v.add vc).linear_image _) j (fun x y => by rw [b];exact c.rows same right x y)
  rw [show Prod.fst '' (c.flat '' (P+C)) = c.p '' (P+C) from by rw [image_image];rfl] at e
  rw [sum,add_right_comm P Q C,h ((k.add kc).add l)]
  exact congrArg (d * ·) e

end Matheron.Mean.Frame
