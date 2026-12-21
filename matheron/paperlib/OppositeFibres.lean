import GenericFibre
import FibreAverage
import GenericContacts
import TransformCoordinates
import ProjectedExcess
import FactorExchange

/-! Opposite exposed fibres inherit a product identity. There is no
division by the four-dimensional volumes of the two sections. -/
open Set MeasureTheory Module Filter Matheron.Contact Matheron.Liu
open scoped Topology Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "Frame" => (E ≃L[ℝ] (X × Y))
variable {J M : Set (X × Y)} {A R : Set Y} {a x y : X}

def jointAxis {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (a : X) (w : Z →L[ℝ] ℂ) (t : ℝ) : (X × Z) →L[ℝ] ℂ :=
  (Liu.axis (t • a)).comp (ContinuousLinearMap.fst ℝ X Z) +
    w.comp (ContinuousLinearMap.snd ℝ X Z)

def strictPeak {Z : Type} (J : Set (X × Z)) (a x : X) :=
  x ∈ Prod.fst '' J ∧ ∀ z ∈ Prod.fst '' J, ⟪a,x⟫ ≤ ⟪a,z⟫ → z = x

theorem transform_at_peak (k : IsCompact J) (d : Body (Prod.fst '' J)) {u p : X}
    (face : ∀ y ∈ Prod.fst '' J, ⟪u,y⟫ = d.support 0 u → y = p)
    (avg : Tendsto (tiltedMean (Prod.fst '' J) u (fibreVolume J)) atTop (𝓝 (fibreVolume J p)))
    (w : Y →L[ℝ] ℂ) :
    Tendsto (fun t => Fibre.laplace J (jointAxis u w t) /
      (laplace (Prod.fst '' J) (t • u) : ℂ)) atTop (𝓝 (Fibre.laplace (sec4 J p) w)) := by
  let G (y : Y) := Complex.exp (w y)
  have cg : Continuous G := w.continuous.cexp
  have cf := cg.comp (@continuous_snd X Y _ _)
  obtain ⟨i,B,bound⟩ := fibreIntegral_bounds k cf
  have lim := weighted_fibre k d u p face avg (A := fun _ => 1) continuous_const cg i bound
    (by intro y; rw [one_mul]; rfl)
  refine lim.congr' (Eventually.of_forall fun t => ?_)
  have cw : Continuous (fun z : X => (Real.exp ⟪t • u,z⟫ : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (innerSL ℝ (t • u)).continuous)
  rw [← fibreIntegral_fubini k cf cw]
  refine congrArg (fun z : ℂ => z / (laplace (Prod.fst '' J) (t • u) : ℂ)) ?_
  unfold Fibre.laplace
  apply integral_congr_ae
  filter_upwards with z
  change (Real.exp ⟪t • u,z.1⟫ : ℂ) * Complex.exp (w z.2) =
    Complex.exp ((⟪t • u,z.1⟫ : ℂ) + w z.2)
  rw [Complex.ofReal_exp,Complex.exp_add]

theorem peak_limit (k : IsCompact J) (v : Convex ℝ J) (d : Body (Prod.fst '' J)) :
    ∀ᶠ r in residual ℝ, ∀ b : ℝ, b ≠ 0 →
      let u := b • (unit2 0 + r • unit2 1)
      ∀ x, strictPeak J u x → ∀ w : Y →L[ℝ] ℂ,
        Tendsto (fun t => Fibre.laplace J (jointAxis u w t) /
          (laplace (Prod.fst '' J) (t • u) : ℂ)) atTop (𝓝 (Fibre.laplace (sec4 J x) w)) := by
  filter_upwards [generic_section_mean k v d] with r hr b nb u x hx w
  obtain ⟨z,_,face,avg⟩ := hr b nb
  obtain ⟨p,hp,eq,mx⟩ := d.max_support 0 u
  have xp : p = x := hx.2 p hp (by simpa using mx x hx.1)
  have pz : p = z := face p hp (by rw [sub_zero] at eq; exact eq.symm)
  subst z
  subst x
  exact transform_at_peak k d face avg w

/-- At opposite exposed points of the common base one obtains a cross
product of transforms. The fibres may differ and may have zero volume. -/
theorem opposed_section_products (k : IsCompact J) (v : Convex ℝ J)
    (l : IsCompact M) (c : Convex ℝ M) (d : Body (Prod.fst '' J))
    (base : Prod.fst '' M = Prod.fst '' J)
    (pair : ∀ w, Fibre.pair J w = Fibre.pair M w) :
    ∀ᶠ r in residual ℝ, let u := unit2 0 + r • unit2 1
      ∀ x y, strictPeak J u x → strictPeak J (-u) y →
        ∀ w : Y →L[ℝ] ℂ, Fibre.laplace (sec4 J x) w * Fibre.laplace (sec4 J y) (-w) =
          Fibre.laplace (sec4 M x) w * Fibre.laplace (sec4 M y) (-w) := by
  have dm : Body (Prod.fst '' M) := by rwa [base]
  filter_upwards [peak_limit k v d,peak_limit l c dm] with r h g u x y hx hy w
  have a := h 1 one_ne_zero
  have b := h (-1) (by norm_num)
  have a' := g 1 one_ne_zero
  have b' := g (-1) (by norm_num)
  simp only [one_smul,neg_smul,strictPeak,base] at a b a' b'
  have left := (a x hx w).mul (b y hy (-w))
  have right := (a' x hx w).mul (b' y hy (-w))
  refine tendsto_nhds_unique_of_eventuallyEq left right (Eventually.of_forall fun t => ?_)
  have neg : jointAxis (-u) (-w) t = -jointAxis u w t := by
    apply ContinuousLinearMap.ext
    intro z
    change (⟪t • (-u),z.1⟫ : ℂ) + -w z.2 = -((⟪t • u,z.1⟫ : ℂ) + w z.2)
    rw [smul_neg,inner_neg_left,Complex.ofReal_neg,neg_add]
  change Fibre.laplace J (jointAxis u w t) / _ * (Fibre.laplace J (jointAxis (-u) (-w) t) / _) =
    Fibre.laplace M (jointAxis u w t) / _ * (Fibre.laplace M (jointAxis (-u) (-w) t) / _)
  rw [neg,div_mul_div_comm,div_mul_div_comm,← Fibre.pair,← Fibre.pair,pair]

section Vertical
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def verticalSum (J : Set (X × Z)) (A : Set Z) :=
  J + (LinearMap.inr ℝ X Z) '' A

theorem verticalSum_base {A : Set Z} (J : Set (X × Z)) (n : A.Nonempty) :
    Prod.fst '' verticalSum J A = Prod.fst '' J := by
  ext x
  constructor
  · rintro ⟨_,⟨p,hp,_,⟨y,_,rfl⟩,rfl⟩,rfl⟩
    exact ⟨p,hp,by change p.1 = p.1 + 0; rw [add_zero]⟩
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨z,hz⟩ := n
    exact ⟨_,⟨p,hp,_,⟨z,hz,rfl⟩,rfl⟩,by change p.1 + 0 = p.1; rw [add_zero]⟩

theorem verticalSum_section (J : Set (X × Z)) (A : Set Z) (x : X) :
    sec4 (verticalSum J A) x = sec4 J x + A := by
  ext y
  constructor
  · rintro ⟨⟨a,b⟩,hp,_,⟨v,hv,rfl⟩,eq⟩
    change (a+0,b+v) = (x,y) at eq
    rw [add_zero] at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨_,hp,v,hv,rfl⟩
  rintro ⟨b,hb,v,hv,rfl⟩
  exact ⟨(x,b),hb,_,⟨v,hv,rfl⟩,Prod.ext (add_zero _) rfl⟩

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Set F} {e : F ≃L[ℝ] (X × Z)}

theorem thicken_image {c : X} (v : ∀ p ∈ P, (e p).1 = c) (Q : Set F) :
    (fun z => e z - (c,0)) '' (Q+P) = verticalSum (e '' Q) (Prod.snd '' (e '' P)) := by
  have eq (z p : F) (hp : p ∈ P) : e (z+p) - (c,0) = e z + (0,(e p).2) := by
    rw [map_add,add_sub_assoc,← v p hp]
    exact congrArg (e z + ·) (Prod.ext (by simp) (by simp))
  ext w
  constructor
  · rintro ⟨_,⟨z,hz,p,hp,rfl⟩,rfl⟩
    exact ⟨_,⟨z,hz,rfl⟩,_,⟨_,⟨_,⟨p,hp,rfl⟩,rfl⟩,rfl⟩,(eq z p hp).symm⟩
  · rintro ⟨_,⟨z,hz,rfl⟩,_,⟨_,⟨_,⟨p,hp,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    exact ⟨_,⟨z,hz,p,hp,rfl⟩,eq z p hp⟩

theorem negative_vertical (e : F ≃L[ℝ] (X × Z)) (P : Set F) : Prod.snd '' (e '' (-P)) = -(Prod.snd '' (e '' P)) := by
  change (LinearMap.snd ℝ X Z) '' (e '' (-P)) = -((LinearMap.snd ℝ X Z) '' (e '' P))
  rw [image_neg,image_neg]

end Vertical

private theorem shifted_section (J : Set (X × Y)) (A : Set Y) (k : IsCompact A)
    (kr : IsCompact R) {s : Y} (h : sec4 J x = (fun z => z-s) '' R) (w : Y →L[ℝ] ℂ) :
    Fibre.laplace (sec4 (verticalSum J A) x) w =
      Complex.exp (-w s) * Fibre.laplace (R + A) w := by
  have v : ∀ p ∈ (LinearMap.inr ℝ X Y) '' A, p.1 = (0 : X) := by
    rintro _ ⟨z,_,rfl⟩; rfl
  have f := sec4_vertical_copy v h
  rw [add_zero,image_image] at f
  change sec4 (verticalSum J A) x = (fun z => z-s) '' (R + id '' A) at f
  rw [image_id] at f
  rw [f,Fibre.translate_laplace (kr.add k)]

/-- A common model at two opposite contacts gives a genuine
four-dimensional covariogram identity, with arbitrary translations. -/
private theorem thick_copies_pair (k : IsCompact J) (v : Convex ℝ J) (d : Body (Prod.fst '' J))
    (hA : Body A)
    (pair : ∀ w, Fibre.pair (verticalSum J A) w = Fibre.pair (verticalSum J (-A)) w) :
    ∀ᶠ r in residual ℝ, let u := unit2 0 + r • unit2 1
      ∀ R : Set Y, IsCompact R → StrictCopy J R u → StrictCopy J R (-u) →
        ∀ w, Fibre.pair (R + A) w = Fibre.pair (R + -A) w := by
  have n := hA.full.mono interior_subset
  have b := verticalSum_base J n
  have c := verticalSum_base J ((reflected_body hA).full.mono interior_subset)
  have kt {T : Set Y} (h : Body T) : IsCompact (verticalSum J T) :=
    k.add (h.compact.image (LinearMap.inr ℝ X Y).continuous_of_finiteDimensional)
  have vt {T : Set Y} (h : Body T) : Convex ℝ (verticalSum J T) :=
    v.add (h.convex.linear_image (LinearMap.inr ℝ X Y))
  have dm : Body (Prod.fst '' verticalSum J A) := by rwa [b]
  have h := opposed_section_products (kt hA) (vt hA) (kt (reflected_body hA))
    (vt (reflected_body hA)) dm (c.trans b.symm) pair
  filter_upwards [h] with r prod u R kr p q
  obtain ⟨x,s,hx,fx,ex⟩ := p
  obtain ⟨y,t,hy,fy,ey⟩ := q
  dsimp only at prod
  simp only [strictPeak,b] at prod
  intro w
  have step := prod x y ⟨hx,fx⟩ ⟨hy,fy⟩ w
  rw [shifted_section J A hA.compact kr ex,shifted_section J A hA.compact kr ey,
    shifted_section J (-A) hA.compact.neg kr ex,shifted_section J (-A) hA.compact.neg kr ey,
    mul_mul_mul_comm,mul_mul_mul_comm (Complex.exp (-w s)) (Fibre.laplace (R + -A) w)] at step
  exact mul_left_cancel₀ (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)) step

variable {K L P Q : Set E} {e : Frame}

theorem pair_reflect {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] {C : Set Z} (k : IsCompact C)
    (w : Z →L[ℝ] ℂ) : Fibre.pair (-C) w = Fibre.pair C w := by
  have neg (w : Z →L[ℝ] ℂ) : Fibre.laplace (-C) w = Fibre.laplace C (-w) := by
    rw [Fibre.laplace,Fibre.laplace,← integral_indicator k.neg.measurableSet,
      ← integral_indicator k.measurableSet,← integral_neg_eq_self (C.indicator _) volume]
    apply integral_congr_ae
    filter_upwards with p
    have e : p ∈ -C ↔ -p ∈ C := Iff.rfl
    by_cases hp : -p ∈ C <;> simp [e,hp]
  rw [Fibre.pair,Fibre.pair,neg,neg,neg_neg,mul_comm]

theorem reflected_covariogram {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] {C : Set Z} (h : Body C) :
    covariogram C = covariogram (-C) :=
  (covariogram_iff_exponential_product h (reflected_body h)).mpr
    fun w => (pair_reflect h.compact w).symm

theorem vertical_pair (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (sum : K = Q+P) (diff : L = Q + -P) {c : X} (v : ∀ p ∈ P, (e p).1 = c)
    (k : IsCompact Q) (cv : Convex ℝ Q) (d : Body (Prod.fst '' (e '' Q)))
    (hA : Body (Prod.snd '' (e '' P))) :
    ∀ᶠ r in residual ℝ, let u := unit2 0 + r • unit2 1
      ∀ R : Set Y, IsCompact R → StrictCopy (e '' Q) R u → StrictCopy (e '' Q) R (-u) →
        let A := Prod.snd '' (e '' P)
        ∀ w, Fibre.pair (A + R) w = Fibre.pair (A + -R) w := by
  let : (volume : Measure (X × Y)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have neg (p) (hp : p ∈ -P) : (e p).1 = -c := by
    have h := v (-p) hp
    rw [map_neg,Prod.fst_neg] at h
    rw [← h,neg_neg]
  have im := negative_vertical e P
  have H := (Fibre.affine_iff hK hL e.toLinearEquiv (c,0) (-c,0)).mp eq
  change ∀ w, Fibre.pair ((fun z => e z - (c,0)) '' K) w =
    Fibre.pair ((fun z => e z - (-c,0)) '' L) w at H
  rw [sum,diff,thicken_image v,thicken_image neg,im] at H
  have pair := thick_copies_pair (k.image e.continuous)
    (cv.linear_image e.toLinearEquiv.toLinearMap) d hA H
  filter_upwards [pair] with r step u R kr p q A w
  rw [add_comm A R,step R kr p q]
  rw [show A + -R = -(R + -A) by rw [neg_add,neg_neg,add_comm]]
  exact (pair_reflect (kr.add hA.compact.neg) w).symm

end Matheron.Boundary
