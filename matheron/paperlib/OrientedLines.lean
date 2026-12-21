import TiltCoordinates
import RecurringScales

/-! Interpolation in the slope and in the reciprocal tilt parameter.
A single row polynomial applies at both orientations of every column. -/

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)

open Matheron.Boundary Matheron.Liu
variable {u : X}
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "Z" => (E₆ →L[ℝ] ℂ)
variable {K : Set E₆} {f g : Z → ℂ}
local notation "Map₂" => (X →L[ℝ] E₆)
variable {d e : ℕ} {U V : Map₂}

def ray (s : ℝ) : X := unit2 0 + s • unit2 1

def pencil (U : Map₂) : Set Z :=
  {z | ∃ s t : ℂ, z = s • axis (U (unit2 0)) + t • axis (U (unit2 1))}

def chartOf (U : Map₂) : SlopeChart (pencil U) where
  a := axis (U (unit2 0))
  b := axis (U (unit2 1))
  slope z := ⟨1,z,by rw [one_smul]⟩
  vertical z := ⟨0,z,by
    ext1 x
    change z * _ = (0:ℂ) * _ + z * _
    rw [zero_mul,zero_add]⟩
  span _ h := h

theorem dir_eq (U : Map₂) (s : ℝ) :
    (chartOf U).dir s = axis (U (ray s)) := by
  change axis (U (unit2 0)) + (s:ℂ) • axis (U (unit2 1)) = _
  rw [axis_scale,← map_add,← map_smul,← map_add,ray]

theorem ray_mem (U : Map₂) (s : ℝ) : axis (U (ray s)) ∈ pencil U := by
  rw [← dir_eq]
  exact (chartOf U).slope _

theorem signed_mem (U : Map₂) (b s : ℝ) : axis (U (b • ray s)) ∈ pencil U := by
  obtain ⟨p,q,h⟩ := ray_mem U s
  refine ⟨(b:ℂ)*p,(b:ℂ)*q,?_⟩
  rw [map_smul U,← axis_scale,h,smul_add,smul_smul,smul_smul]

theorem generic_degree (hK : Body K) (div : TransformDivisor K f)
    (an : AnalyticOnNhd ℂ f univ) (uni : UniformExpansion f (pencil U)) :
    ∃ d : ℕ, (∀ i ∈ pencil U, Along f i d) ∧
      {s : ℝ | lineJet f d (axis (U (ray s))) 0 = 0}.Finite := by
  obtain ⟨d,h,i,hi,z,nz⟩ := effective_degree uni (div.unit hK) ⟨_,ray_mem U 0⟩
  have fin := regular_slopes (chartOf U) an uni hi nz
  refine ⟨d,h,fin.subset fun s hs => ?_⟩
  change lineJet f d ((chartOf U).dir s) z = 0
  rw [dir_eq]
  exact by_contra fun no =>
    (h _ (ray_mem U s)).top_at_origin hK div an ⟨_,rfl⟩ no hs

def normalizer (D : Set X) (u : X) (a : ℝ) (d e : ℕ) (n : ℕ) :=
  a * (n:ℝ)^e / ((n:ℝ)^d * laplace D ((n:ℝ) • u))

def entry (f : Z → ℂ) (z : E₆) (V : Map₂) (h : E₆) (scale : ℕ → ℝ)
    (n : ℕ) (s r : ℝ) :=
  scale n * val f ((n:ℝ) • z + (n:ℝ) • V (r • ray s) + h)

private theorem row_poly (along : ∀ i ∈ pencil V, Along f i d)
    (z h : E₆) (scale : ℕ → ℝ) (n : ℕ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ d ∧ ∀ s, entry f z V h scale n s 1 = P.eval s := by
  have vert : axis ((n:ℝ) • V (unit2 1)) ∈ pencil V := by
    rw [← axis_scale]
    exact (chartOf V).vertical _
  obtain ⟨P,hP,eq⟩ := (along _ vert).real_sample
    (axis ((n:ℝ) • z + (n:ℝ) • V (unit2 0) + h)) (scale n)
  refine ⟨P,hP,fun s => ?_⟩
  rw [entry,val,one_smul,← eq,axis_scale,← map_add,ray,map_add V,map_smul V s,
    smul_add (n:ℝ),smul_comm s (n:ℝ)]
  congr 4
  abel

theorem row_limit (sf : ShiftBound f) (sg : ShiftBound g)
    (along : ∀ i ∈ pencil V, Along f i d)
    (gu : Along g (axis (U u)) e) (nz : lineJet g e (axis (U u)) 0 ≠ 0)
    {D : Set X} (baseD : Body D) {M : ℝ} (bd : ∀ x, val f (U x) * val g (U x) ≤ M * laplace D x)
    (h : E₆) {a : ℝ} (pa : 0 < a) (F : Ultrafilter ℕ) (top : (F : Filter ℕ) ≤ atTop) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ d ∧ ∀ s r : ℝ, |r| = 1 →
      Tendsto (fun n => entry f (U u) V h (normalizer D u a d e) n s r) F (𝓝 (P.eval s)) := by
  have upper (r : ℝ) : val f (r • U u) * val g (r • U u) ≤ M * laplace D (r • u) := by
    simpa only [map_smul] using bd (r • u)
  let R (n : ℕ) (s : ℝ) := entry f (U u) V h (normalizer D u a d e) n s 1
  choose L lim using fun t => opposite_limits sf sg (along _ (ray_mem V t)) gu nz
    (N := fun r => laplace D (r • u)) (fun _ => baseD.laplace_pos _) upper h pa F top
  have conv (s r : ℝ) (hr : |r| = 1) :
      Tendsto (fun n => entry f (U u) V h (normalizer D u a d e) n s r) F (𝓝 (L s)) := by
    simp only [entry,normalizer,map_smul V r]
    exact lim s r hr
  obtain ⟨S,_,card⟩ := (Set.infinite_univ : (univ : Set ℝ).Infinite).exists_subset_card_eq (d+1)
  obtain ⟨P,hP,ev⟩ := Contact.interpolate_limit (R := R) (U := (F : Filter ℕ)) card
    (row_poly along _ _ _) (fun s _ => ⟨_,conv s 1 abs_one⟩)
  refine ⟨P,hP,fun s r hr => ?_⟩
  have l : Tendsto (fun n => R n s) F (𝓝 (P.eval s)) := ev tendsto_const_nhds
  rw [← tendsto_nhds_unique (conv s 1 abs_one) l]
  exact conv s r hr

end Matheron.DoubleTilt
