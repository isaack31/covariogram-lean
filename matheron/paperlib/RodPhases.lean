import RodTransform
import EndpointGrid
import PlanarFour
import FibreRows
import PeriodicContact

/-! Adding one segment to a plot. On its period plane the extra
term disappears exactly. In a generic direction the limiting phases
are products of the two uniform segment transforms. -/
open Set Filter MeasureTheory Matheron.Contact Matheron.Liu Matheron.DoubleTilt
open scoped Topology Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.Boundary.Endpoint
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "W" => (X →L[ℝ] ℂ)
variable {J : Set (X × X)} {m y c a b : X} {w : W}

private theorem phase_ratio (J : Set (X × X)) (m : X) (w : W) (s : ℝ) :
    phaseMean J m 0 w s =
      Fibre.laplace J (jointAxis m w s) / (laplace (Prod.fst '' J) (s • m) : ℂ) := by
  have E := phase_joint J m w s 1
  change phaseMean J m 0 ((1:ℂ) • w) s =
    (laplace (Prod.fst '' J) (s • m) : ℂ)⁻¹ * Fibre.laplace J
      (jointAxis m ((1:ℂ) • w) s) at E
  rw [one_smul] at E
  rw [div_eq_inv_mul]
  exact E

private theorem cylinder (J : Set (X × X)) (a : X) :
    verticalSum J (rod a) =
      (fun p => p - (0,a)) '' sweep J (0,a+a) 1 := by
  ext p
  constructor
  · rintro ⟨q,hq,_,⟨x,hx,rfl⟩,rfl⟩
    obtain ⟨r,⟨l,h⟩,rfl⟩ := param.mp hx
    refine ⟨q + ((1+r)/2) • ((0:X),a+a),⟨(1+r)/2,⟨by linarith,by linarith⟩,
      by rw [add_sub_cancel_right]; exact hq⟩,?_⟩
    change _ = q + (0,r • a)
    apply Prod.ext
    · simp
    simp only [Prod.snd_sub,Prod.snd_add,Prod.smul_snd]
    module
  rintro ⟨p,⟨r,⟨l,h⟩,hp⟩,rfl⟩
  refine ⟨_,hp,_,⟨_,param.mpr ⟨2*r-1,⟨by linarith,by linarith⟩,rfl⟩,rfl⟩,?_⟩
  change p - r • ((0:X),a+a) + (0,(2*r-1) • a) = p - (0,a)
  apply Prod.ext
  · simp
  simp only [Prod.snd_sub,Prod.snd_add,Prod.smul_snd]
  module

theorem rod_period (k : IsCompact J) (v : Convex ℝ J)
    (nz : w (a+a) ≠ 0) (period : Complex.exp (w (a+a)) = 1) (m c : X) (s : ℝ) :
    phaseMean (verticalSum J (rod a)) m c w s =
      Complex.exp (-(w a)) * phaseMean J m c w s := by
  let : (volume : Measure (X × X)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have mem : (rod a).Nonempty := ⟨a,right_mem_segment ℝ (-a) a⟩
  have e : jointAxis m w s (0,a) = w a := by
    change (⟪s • m,0⟫:ℂ) + w a = _
    rw [inner_zero_right,Complex.ofReal_zero,zero_add]
  rw [phaseMean_shift,phaseMean_shift J,← phaseMean_sweep k v m 0 nz period,
    phase_ratio,phase_ratio,verticalSum_base J mem,sweep_base,cylinder,
    Fibre.translate_laplace (sweep_compact k _ _),e]
  ring

def ShiftLimit (J : Set (X × X)) (m c a b : X) : Prop :=
  ∀ v : W, Tendsto (phaseMean (verticalSum J (rod a)) m (-c) v) atTop
    (𝓝 (uniform a v * (volume.real (rod a + rod b) * uniform b v)))

theorem shift_limit (J : Set (X × X)) (m y c a b : X) (body : Body (rod a + rod b))
    (shape : sliceAt J y = rod b + {c})
    (lim : ∀ v : W, Tendsto (fun s => Fibre.laplace (verticalSum J (rod a))
      (jointAxis m v s) / (laplace (Prod.fst '' J) (s • m) : ℂ)) atTop
        (𝓝 (Fibre.laplace (sec4 J y + rod a) v))) : ShiftLimit J m c a b := by
  intro v
  have eq : (fun x => x-c) '' (sec4 J y + rod a) = rod a + rod b := by
    change (fun x => x-c) '' (sliceAt J y + rod a) = _
    rw [shape,add_right_comm,add_comm (rod b) (rod a)]
    ext x
    constructor
    · rintro ⟨_,⟨u,hu,_,rfl,rfl⟩,rfl⟩
      simpa using hu
    exact fun hx => ⟨x+c,⟨x,hx,c,rfl,rfl⟩,add_sub_cancel_right _ _⟩
  have k : IsCompact (sec4 J y + rod a) := by
    change IsCompact (sliceAt J y + _)
    rw [shape]
    exact ((rod_compact b).add isCompact_singleton).add (rod_compact a)
  have mem : (rod a).Nonempty := ⟨a,right_mem_segment ℝ (-a) a⟩
  rw [← rod_transform body,← eq,Fibre.translate_laplace k]
  exact ((lim v).const_mul (Complex.exp (-(v c)))).congr'
    (Eventually.of_forall fun s => by
      rw [phaseMean_shift,phase_ratio,verticalSum_base J mem,map_neg])

end Matheron.Boundary.Endpoint
