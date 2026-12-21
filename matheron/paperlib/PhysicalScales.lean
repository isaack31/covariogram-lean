import RowScales
import RowSpan
import ScaleLift

/-! Homothety to the shape at a single contact forces a countable
set of scales in the opposite family. Constancy of the first family
is used only later, to lift a paired minimum. -/
open ConvexBody Matheron.Spectrum Matheron.FourRays
open Set Filter Matheron.Boundary Matheron.Liu Matheron.Contact Matheron.Mean
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "V" => (E₆ →L[ℝ] ℂ)
local notation "Coords" => ((X × X) × X)

variable {K : Set E₆} {p q : E₆} {f g : V → ℂ} {m : ℕ → ℕ}
    {φ : E₆ ≃L[ℝ] Coords} {I : Set (X × X)} {F : Family I}
    {a b : BaseContact K} {T : Figure} {v : X}

theorem PhysicalRays.flip {U W : Set X} (h : PhysicalRays K f g p q m φ a b U W) :
    PhysicalRays K g f q p m φ b a W U := by
  obtain ⟨d,l,hf,hg,rows⟩ := h
  refine ⟨l,d,hg,hf,fun w => ?_⟩
  obtain ⟨P,Q,u,t,np,nq,eq,means⟩ := rows w
  refine ⟨Q,P,t,u,nq,np,fun z => ?_,fun c => (means c).symm⟩
  rw [mul_comm,mul_comm ((Q 0).coeff l),add_comm W,eq]

/-- Keep the physical leading coefficient on the right, with both its
row limit and its analytic and growth information. -/
theorem PhysicalRays.leading_zeros (hK : Body K) (an : AnalyticOnNhd ℂ f univ) (typ : FiniteType f)
    (hk : StrictMono m) (sym : -(T : Set X) = T)
    {u : X} (pos : 0 < T.innerSupportFun u)
    {U : Set X} {t : X}
    (h : PhysicalRays K f g p q m φ a b (U + {t}) ((T : Set X) + {v})) :
    ∃ (d l : ℕ) (Q : ℂ → Polynomial ℂ),
      TiltRow K g f q p a.axis b.axis l d (axis (vertical φ u)) (fibreRatio K b.frame b.x) Q ∧
      (Q 0).coeff l ≠ 0 ∧ {z | (Q z).coeff l = 0}.Infinite ∧
      ∀ z, (Q z).coeff l = 0 → Liu.ray (U + (T : Set X) + {t+v}) (axis u) z = 0 := by
  obtain ⟨d,l,_,_,all⟩ := h
  choose P Q _rows other _np nq prod means using all
  obtain ⟨aq,cq,oq⟩ := regular_coeff hK an typ other l
  have ray : RayFamily m ((T : Set X) + {v}) (fun w z => (Q w z).coeff l) :=
    ⟨aq,cq,fun w => (other w).analytic l,oq,nq,scale_coeff other l,fun w c => (means w c).2⟩
  refine ⟨d,l,Q u,other u,nq u,ray.infinite_zeros hk sym pos,fun z hz => ?_⟩
  rw [← singleton_add_singleton,add_add_add_comm,← prod,hz,mul_zero,zero_div]

private theorem right_row (hK : Body K) (an : AnalyticOnNhd ℂ f univ) (typ : FiniteType f)
    (hk : StrictMono m) (sym : -(T : Set X) = T) (body : Body (T : Set X))
    {u : X} (pos : 0 < T.innerSupportFun u) {r : ℝ} (pr : 0 < r)
    {U : Set X} {t : X} (sc : U + (T : Set X) = r⁻¹ • (T : Set X))
    (h : PhysicalRays K f g p q m φ a b (U + {t}) ((T : Set X) + {v})) :
    ∃ (d l : ℕ) (Q : ℂ → Polynomial ℂ),
      TiltRow K g f q p a.axis b.axis l d (axis (vertical φ u)) (fibreRatio K b.frame b.x) Q ∧
      (Q 0).coeff l ≠ 0 ∧ {z | (Q z).coeff l = 0}.Infinite ∧
      ∀ z, (Q z).coeff l = 0 → Liu.ray (T : Set X) (axis u) (z / r) = 0 := by
  obtain ⟨d,l,Q,row,nz,many,zero⟩ := h.leading_zeros hK an typ hk sym pos
  refine ⟨d,l,Q,row,nz,many,fun z hz => ?_⟩
  apply ray_scale_zero body pr (a := t+v)
  rw [← sc]
  exact zero z hz

def Family.DilatesOf (F : Family I) (T : Set X) :=
  ∀ i, ∃ t : ℝ, F.sets i = t • T

private theorem size_parameter (T : Figure) (sym : -(T : Set X) = T)
    (U : Figure) (dilate : ∃ t : ℝ, (U : Set X) = t • (T : Set X)) :
    ∃ r ∈ Ioc (0:ℝ) 1, (U : Set X) = ((1-r)/r) • (T : Set X) ∧
      (U : Set X) + (T : Set X) = r⁻¹ • (T : Set X) := by
  obtain ⟨t,pt,eq⟩ := positive_scale sym dilate
  have p : 0 < t+1 := by positivity
  refine ⟨(t+1)⁻¹,⟨inv_pos.mpr p,inv_le_one_of_one_le₀ (by linarith)⟩,?_,?_⟩
  · rw [eq,show (1-(t+1)⁻¹)/(t+1)⁻¹ = t by field_simp; ring]
  rw [eq,inv_inv,T.convex.add_smul pt zero_le_one,one_smul]

theorem scaled_of_dilates (hK : Body K) (an : AnalyticOnNhd ℂ f univ) (typ : FiniteType f)
    (hk : StrictMono m) {U : X →L[ℝ] E₆}
    (expan : UniformExpansion (recentered g q) (pencil U))
    (sym : -(T : Set X) = T) (dilates : F.DilatesOf (T : Set X))
    (body : ∀ i, Body (F.sets i + (T : Set X)))
    (A : F.idx → BaseContact K) (axes : ∀ i, (A i).axis = axis (U (normal i)))
    (rows : ∀ i, PhysicalRays K f g p q m φ (A i) b
      (F.sets i + {F.shift i}) ((T : Set X) + {v})) :
    F.ScaledCopies (T : Set X) := by
  choose r pr eq sc using fun i => size_parameter T sym (F.shape i) (dilates i)
  refine ⟨r,pr,eq,?_⟩
  have full : Body (T : Set X) := by
    refine ⟨T.convex,T.isCompact,?_⟩
    obtain ⟨s,hs⟩ := (dense_of_mem_residual F.generic).nonempty
    let i := F.plus ⟨s,hs⟩
    have h := (body i).full
    change (interior ((F.shape i : Set X) + (T : Set X))).Nonempty at h
    rw [sc,interior_smul₀ (inv_pos.mpr (pr i).1).ne'] at h
    obtain ⟨_,x,hx,_⟩ := h
    exact ⟨x,hx⟩
  obtain ⟨u,hu⟩ := exists_ne (0:X)
  have pos : 0 < T.innerSupportFun u := by
    rw [support_eq]
    exact (panel_axis full sym hu).1
  choose d l Q tilted nz many zero using fun s : ↥F.slopes =>
    right_row hK an typ hk sym full pos (pr (F.plus s)).1 (sc (F.plus s))
      (rows (F.plus s))
  obtain ⟨D,along⟩ := expan
  let c := axis (U (unit2 1))
  have verticals (t : ℂ) : Along (recentered g q) (t • c) D :=
    along _ ⟨0,t,by
      ext1 z
      change t * c z = (0:ℂ) * _ + t * c z
      rw [zero_mul,zero_add]⟩
  let x (s : ↥F.slopes) := (s.val:ℂ)
  have inj : Function.Injective x := Complex.ofReal_injective.comp Subtype.val_injective
  have valid := ray_valid full (axis u)
  refine countable_row_scales (K := K) (a := axis (U (unit2 0))) (j := b.axis)
    (w := axis (vertical φ u)) (Z := fibreRatio K b.frame b.x) (g := f) (q := p)
    verticals inj (grid_countable valid.entire ⟨0,valid.at_zero.trans_ne one_ne_zero⟩)
    (r ∘ F.plus) (fun s => (pr (F.plus s)).1) d l Q ?_ nz many zero
  intro s
  have e : (A (F.plus s)).axis = axis (U (unit2 0)) + x s • c := by
    rw [axes]
    have plus : normal (F.plus s) = ray s := by
      simp [normal,Family.plus,Family.index,Family.signOf]
    rw [plus,ray,map_add U,map_smul U,map_add,← axis_scale]
  rw [← e]
  exact tilted s

end Matheron.DoubleTilt
