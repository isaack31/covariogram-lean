import LensLongFace
import LensRigidity

open Set
open scoped Pointwise
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

variable {D : Set Base} {r : Base → ℝ}

/-- This condition is only imposed on the boundary below the maximum.
It permits a flat maximum as well as affine pieces transverse to a face. -/
def NoBoundaryBand (D : Set Base) (r : Base → ℝ) : Prop :=
  ∀ n : RealTest, n ≠ 0 → ∀ x ∈ contacts D n, (∃ z ∈ D, r x < r z) → ¬ LayeredAt D r n x

/-- The same interior midpoint tests strict concavity and local
dependence on height. The test only concerns points below the maximum. -/
theorem FirstRatio.tested_spans (h : FirstRatio D r) (k : IsCompact D) (b : ConcaveOn ℝ D r)
    (full : (interior D).Nonempty) (c : ContinuousOn r D)
    (nc : ∃ x ∈ D, ∃ y ∈ D, r x ≠ r y) (shape : StrictConcaveOn ℝ D r ∨ NoBoundaryBand D r)
    (n : RealTest) (hn : n ≠ 0) (τ : RealTest)
    (axes : ∀ u v, n u = n v → τ u = τ v → u = v) :
    faceSpan D n τ = faceSpan D (-n) τ := by
  have bound (u : RealTest) (hu : u ≠ 0)
      (ax : ∀ x y, u x = u y → τ x = τ y → x = y) :
      faceSpan D u τ ≤ faceSpan D (-u) τ := by
    by_contra! lt
    obtain ⟨a,ha,d,hd,ad,flat,⟨z,hz,g⟩,near⟩ := h.long_face k b full c nc hu ax lt
    have half : (0:ℝ) < 1/2 := by norm_num
    have sum : (1/2:ℝ)+1/2 = 1 := by norm_num
    let x := (1/2:ℝ) • a + (1/2:ℝ) • d
    have hx : x ∈ contacts D u := convex_contacts b.1 u ha hd half.le half.le sum
    rcases shape with strict|no
    · have ne : a ≠ d := fun e => ad.ne (congrArg τ e)
      have l := strict.2 ha.1 hd.1 ne half half sum
      rw [flat d hd,flat x hx,← add_smul,sum,one_smul] at l
      exact lt_irrefl _ l
    · apply no u hu x hx ⟨z,hz,(flat x hx).trans_lt g⟩
      apply near x hx
      simp only [x,map_add,map_smul,smul_eq_mul,mem_Ioo]
      constructor <;> linarith
  exact le_antisymm (bound n hn axes)
    (by simpa using bound (-n) (neg_ne_zero.mpr hn) (transverse_neg axes))

theorem FirstRatio.polygon (h : FirstRatio D r) (k : IsCompact D) (b : ConcaveOn ℝ D r)
    (full : (interior D).Nonempty) (c : ContinuousOn r D)
    (nc : ∃ x ∈ D, ∃ y ∈ D, r x ≠ r y) (poly : Polygonal D)
    (shape : StrictConcaveOn ℝ D r ∨ NoBoundaryBand D r) :
    ∃ o, CommonCentre D r o :=
  h.polygon_of_spans k b.1 full c poly (h.tested_spans k b full c nc shape)

def TestedProfile (D : Set Base) (r : Base → ℝ) : Prop :=
  GeometricProfile D r ∨ (Polygonal D ∧ (StrictConcaveOn ℝ D r ∨ NoBoundaryBand D r))

theorem PlanarCase.excludes_tested (h : PlanarCase D r) : ¬ TestedProfile D r := by
  rintro (geo|⟨poly,shape⟩)
  · exact h.excludes geo
  obtain ⟨x,hx,y,hy,_,_,ne,_⟩ := h.varies
  have p := h.parity.firstRatio h.compact h.full
  obtain ⟨o,centre⟩ := p.polygon h.compact h.concave h.full h.continuous
    ⟨x,interior_subset hx,y,interior_subset hy,ne⟩ poly shape
  exact h.asymmetric ⟨o+o,centre.1⟩

local notation "E₆" => EuclideanSpace ℝ (Fin 6)
variable {K L P Q : Set E₆} {p q z : E₆ →ₗ[ℝ] Base} {C F : Set Base} {s : Base → ℝ}

/-- The fixed templates of the selected split need not be centred. -/
theorem product_of_tested_profiles
    (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (bad : ¬ Equivalent K L) (a : AmbiguousSplit K L P Q)
    (ap : ¬ HasCentre ((directions Q).mkQ '' K)) (aq : ¬ HasCentre ((directions P).mkQ '' K))
    (ak : Mean.Balanced K P Q) (al : Mean.Balanced L P Q)
    (kp : LinearMap.ker p = directions Q) (kq : LinearMap.ker q = directions P)
    (iz : Function.Injective (z.comp (directions P ⊓ directions Q : Submodule ℝ E₆).subtype))
    (c : Model C) (d : Model F) (H : Sections P p z C r) (J : Sections Q q z F s)
    (cr : ContinuousOn r (p '' P)) (cs : ContinuousOn s (q '' Q))
    (left : TestedProfile (p '' P) r) (right : TestedProfile (q '' Q) s) :
    ((∀ x ∈ p '' P, ∀ y ∈ p '' P, r x = r y) ∨
      (∀ x ∈ q '' Q, ∀ y ∈ q '' Q, s x = s y)) ∧ ProductPair K L := by
  obtain ⟨_,_,a⟩ := balanced_alternative hK hL eq bad a ap aq ak al kp kq iz c d H J cr cs
  exact a.resolve_right (fun v => v.elim (fun t => t.excludes_tested left) (fun t => t.excludes_tested right))

end Matheron.Fibre.Modes.Horizontal
