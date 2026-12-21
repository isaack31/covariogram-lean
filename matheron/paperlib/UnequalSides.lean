import TiltedSide
import ScaledTest

/-! Geometric input for the selected horizontal expansions. One side
opposite a point suffices. For paired sides, two independent directions
with unequal lengths suffice. -/
open Set MeasureTheory Filter
open scoped ENNReal Pointwise Topology
noncomputable section
namespace Matheron.Contact.Facet
local notation "Y" => EuclideanSpace ℝ (Fin 5)
open Module Matheron.Liu
open scoped RealInnerProductSpace
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "Frame" => (E ≃L[ℝ] (ℝ × Y))
local notation "Form" => (E →ₗ[ℝ] ℝ)
variable {l r : Form} {e : Frame} {K L P Q : Set E} {x y p u v : E}

variable {b : C(E,ℝ)}

/-- In the (l,r) projection the top contains a longer interval than
one enclosing the entire bottom. The endpoints need not be extremal. -/
def Longer (P : Set E) (l r : Form) : Prop :=
  ∃ p ∈ P, ∃ x ∈ P, ∃ y ∈ P, l p < l x ∧ l y = l x ∧
    (∀ z ∈ P, l z ∈ Icc (l p) (l x)) ∧
    ∃ α β : ℝ, β - α < r x - r y ∧
      ∀ z ∈ P, l z = l p → r z ∈ Icc α β

/-- The two coordinates identify the exact quotient. A singleton
bottom replaces the second comparison of lengths. -/
def UnequalSides (P Q : Set E) : Prop :=
  ∃ l r : Form, (∀ z, l z = 0 ∧ r z = 0 ↔ z ∈ directions Q) ∧
    Longer P l r ∧ (Longer P r l ∨
      ∃ c : ℝ, ∀ z ∈ P, (∀ a ∈ P, l z ≤ l a) → r z = c)

/-- Align the midpoints by a shear. This does not change the normal. -/
theorem Longer.shear (h : Longer P l r) :
    ∃ (c : ℝ) (p x y : E), Side P l (r + c • l) p x y := by
  obtain ⟨p,hp,x,hx,y,hy,wide,eq,range,α,β,len,bot⟩ := h
  let c := ((α + β - r x - r y)/2) / (l x - l p)
  have hc : c * (l x - l p) = (α + β - r x - r y)/2 :=
    div_mul_cancel₀ _ (sub_pos.mpr wide).ne'
  refine ⟨c,p,x,y,hp,hx,hy,wide,eq,range,?_⟩
  intro t ht et
  obtain ⟨lo,hi⟩ := bot _ ht et
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,et,eq]
  constructor <;> linarith

theorem Longer.line (h : Longer P l r) (hK : Body K) (hL : Body L)
    (sum : K = P+Q) (diff : L = P-Q)
    (ker : ∀ z, l z = 0 ∧ r z = 0 ↔ z ∈ directions Q)
    (hu : ∀ z, ⟪u,z⟫ = l z) : LineTest K L u := by
  obtain ⟨c,p,x,y,s⟩ := h.shear
  refine s.line hK hL sum diff ?_ hu
  intro z
  rw [← ker]
  exact and_congr_right fun e => by simp [e]

private theorem spanning (h : Longer P l r)
    (ker : ∀ z, l z = 0 ∧ r z = 0 ↔ z ∈ directions (summand b))
    (hu : ∀ z, ⟪u,z⟫ = l z) (hv : ∀ z, ⟪v,z⟫ = r z) :
    ∀ i ∈ horizontal b, ∃ c d : ℂ, i = c • Liu.axis u + d • Liu.axis v := by
  obtain ⟨c,_,_,_,s⟩ := h.shear
  obtain ⟨A,B,lA,rA,lB,rB⟩ := s.coordinates
  simp only [LinearMap.add_apply,LinearMap.smul_apply,lA,lB,mul_zero,add_zero,
    smul_eq_mul,mul_one] at rA rB
  let a := A + c • B
  have ha : l a = 1 := by simp [a,lA,lB]
  have ra : r a = 0 := by simpa [a,rB] using rA
  intro i hi
  refine ⟨i a,i B,?_⟩
  ext1 z
  have e := hi (z - (l z • a + r z • B)) ((ker _).mp (by simp [ha,ra,lB,rB]))
  rw [map_sub,map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul] at e
  change i z = i a * (⟪u,z⟫:ℂ) + i B * (⟪v,z⟫:ℂ)
  rw [hu,hv,sub_eq_zero.mp e]
  ring

private theorem point_trace (hK : Body K) (sum : K = P+Q)
    (ker : ∀ z, l z = 0 ∧ r z = 0 ↔ z ∈ directions Q)
    (hu : ∀ z, ⟪u,z⟫ = l z) (hv : ∀ z, ⟪v,z⟫ = r z)
    (point : ∃ c : ℝ, ∀ z ∈ P, (∀ a ∈ P, l z ≤ l a) → r z = c) :
    TransverseTrace K u v := by
  obtain ⟨c,hc⟩ := point
  obtain ⟨a,ha⟩ := hK.full.mono interior_subset
  rw [sum] at ha
  obtain ⟨_,_,q,hq,_⟩ := ha
  have single : ∀ t ∈ K, ⟪-u,t⟫ = hK.support 0 (-u) → ⟪v,t⟫ = c+r q := by
    intro t ht hit
    rw [sum] at ht
    obtain ⟨z,hz,w,hw,rfl⟩ := ht
    have low (a : E) (ha : a ∈ P) : l z ≤ l a := by
      have le : ⟪-u,a+w⟫ ≤ hK.support 0 (-u) := by
        change ⟪-u,a+w⟫ ≤ supportValue K 0 (-u)
        simpa only [sub_zero] using hK.le_support 0 (-u)
          (show a+w ∈ K by rw [sum]; exact ⟨a,ha,w,hw,rfl⟩)
      rw [← hit,inner_neg_left,inner_neg_left,hu,hu,neg_le_neg_iff,map_add,map_add] at le
      exact le_of_add_le_add_right le
    have h := ((ker (w-q)).mpr (Submodule.subset_span ⟨w,hw,q,hq,rfl⟩)).2
    rw [map_sub,sub_eq_zero] at h
    rw [hv,map_add,h,hc _ hz low]
  intro t hit
  exact trace_of_face hK single t ⟨hit.2,by simpa only [neg_neg] using hit.1⟩

theorem UnequalSides.tangent (side : UnequalSides P (summand b)) (hK : Body K) (hL : Body L)
    (sum : K = P + summand b) (diff : L = P - summand b) : TangentAxis K L b := by
  obtain ⟨l,r,ker,h,alt⟩ := side
  obtain ⟨u,hu⟩ := dual l
  obtain ⟨v,hv⟩ := dual r
  refine ⟨u,?_,v,?_,spanning h ker hu hv,h.line hK hL sum diff ker hu,?_⟩
  · exact ((directions (summand b)).mem_orthogonal' _).mpr
      fun t ht => (hu t).trans ((ker t).mpr ht).1
  · exact ((directions (summand b)).mem_orthogonal' _).mpr
      fun t ht => (hv t).trans ((ker t).mpr ht).2
  rcases alt with longer | point
  · exact .inl (longer.line hK hL sum diff (fun z => and_comm.trans (ker z)) hv)
  exact .inr (point_trace hK sum ker hu hv point)

theorem UnequalSides.direction (side : UnequalSides P (summand b)) (hK : Body K) (hL : Body L)
    (sum : K = P + summand b) (diff : L = P - summand b) : DirectionTest K L b :=
  .inr (.inr (side.tangent hK hL sum diff))

variable {a : C(E,ℝ)}

/-- Both expansions hold for the original selected factors and every
choice of their centres. No assumption of failure of classification is used. -/
theorem facet_expansions (hK : Body K) (hL : Body L)
    (sum : K = summand a + summand b) (diff : L = summand a - summand b)
    (sel : Surface.SelectedRates hK hL a b)
    (left : UnequalSides (summand b) (summand a)) (right : UnequalSides (summand a) (summand b))
    {f g : (E →L[ℝ] ℂ) → ℂ} {k : ℕ → ℕ} (F : Factorization K L f g)
    (hk : StrictMono k) (af : AxisGrowth f k a) (ag : AxisGrowth g k b) :
    (∀ p ∈ summand a, UniformExpansion (recentered f p) (horizontal a)) ∧
    (∀ q ∈ summand b, UniformExpansion (recentered g q) (horizontal b)) := by
  have sm := sum.trans (add_comm _ _)
  have df : -L = summand b - summand a := by rw [diff,sub_eq_add_neg,neg_add,neg_neg,add_comm,sub_eq_add_neg]
  have ca : CenteredGrowth f k a := fun p hp =>
    ⟨af.recenter p,fun u hu => sub_eq_zero.mpr
      (rate_on_orthogonal hK sm (fun v => (sel.rates.sum v).trans (add_comm _ _)) hp hu)⟩
  have cb : CenteredGrowth g k b := fun q hq =>
    ⟨ag.recenter q,fun u hu => sub_eq_zero.mpr (rate_on_orthogonal hK sum sel.rates.sum hq hu)⟩
  obtain ⟨sf,sg⟩ := F.shift_bounds hK hL
  constructor
  · intro p hp
    exact (left.tangent hK (reflected_body hL) sm df).expansion hK (reflected_body hL)
      (F.exchange hL) ⟨g,F.analyticB,F.left⟩ F.hermitianA F.typeA F.analyticA
      (fun z hz => by rw [hz,zero_mul]) sf hk ca hp
  intro q hq
  exact (right.tangent hK hL sum diff).expansion hK hL F
    ⟨f,F.analyticA,fun v => (F.left v).trans (mul_comm _ _)⟩ F.hermitianB F.typeB F.analyticB
    (fun _ hz => hz) sg hk cb hq

end Matheron.Contact.Facet
