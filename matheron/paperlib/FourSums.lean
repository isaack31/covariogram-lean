import RepeatedSections

/-! The four-sum identity. Equality of the covariograms of `Q+P` and
`Q-P` is the identity for `Q,-Q,P,-P`. At generic opposite contacts of
the base of `Q` it passes to the two exposed sections, whatever their
shapes. No factorization, growth rate or polynomial expansion is used. -/
open Set MeasureTheory Module Filter Matheron.Contact Matheron.Liu
open scoped Topology Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "Frame" => (E ≃L[ℝ] (X × Y))

theorem neg_laplace {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] {C : Set Z} (k : IsCompact C)
    (w : Z →L[ℝ] ℂ) : Fibre.laplace (-C) w = Fibre.laplace C (-w) := by
  rw [Fibre.laplace,Fibre.laplace,← integral_indicator k.neg.measurableSet,
    ← integral_indicator k.measurableSet,← integral_neg_eq_self (C.indicator _) volume]
  apply integral_congr_ae
  filter_upwards with p
  have e : p ∈ -C ↔ -p ∈ C := Iff.rfl
  by_cases hp : -p ∈ C <;> simp [e,hp]

section General
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasureSpace F]

/-- The two ways of pairing the summands give the same convolution
of indicator functions, written with exponential transforms. -/
def FourSum (a a' b b' : Set F) : Prop :=
  ∀ w : F →L[ℝ] ℂ, Fibre.laplace (a+b) w * Fibre.laplace (a'+b') w =
    Fibre.laplace (a+b') w * Fibre.laplace (a'+b) w

variable {a a' b b' : Set F}

theorem FourSum.swap (h : FourSum a a' b b') : FourSum b b' a a' := by
  intro w
  have t := h w
  rw [add_comm a b,add_comm a' b',add_comm a b',add_comm a' b,
    mul_comm (Fibre.laplace (b'+a) w)] at t
  exact t

theorem laplace_zero (C : Set F) : Fibre.laplace C 0 = (volume.real C : ℂ) := by
  unfold Fibre.laplace
  simp [Measure.real]

/-- At zero frequency the identity compares four volumes. -/
theorem FourSum.volumes (h : FourSum a a' b b') :
    volume.real (a+b) * volume.real (a'+b') = volume.real (a+b') * volume.real (a'+b) := by
  have t := h 0
  rw [laplace_zero,laplace_zero,laplace_zero,laplace_zero] at t
  exact_mod_cast t

end General

section Translate
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasureSpace F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure]
    {a a' b : Set F}

/-- A translate of the second summand always satisfies the identity. -/
theorem FourSum.of_translate (ka : IsCompact a) (ka' : IsCompact a') (kb : IsCompact b)
    (c : F) : FourSum a a' b ((fun y => y - c) '' b) := by
  have move (s : Set F) : s + (fun y => y - c) '' b = (fun y => y - c) '' (s + b) := by
    ext z
    constructor
    · rintro ⟨p,hp,_,⟨q,hq,rfl⟩,rfl⟩
      exact ⟨p+q,⟨p,hp,q,hq,rfl⟩,add_sub_assoc p q c⟩
    · rintro ⟨_,⟨p,hp,q,hq,rfl⟩,rfl⟩
      exact ⟨p,hp,_,⟨q,hq,rfl⟩,(add_sub_assoc p q c).symm⟩
  intro w
  rw [move a,move a',Fibre.translate_laplace (ka.add kb),
    Fibre.translate_laplace (ka'.add kb)]
  ring

end Translate

variable {K L P Q : Set E} {e : Frame} {J : Set (X × Y)} {A : Set Y}

/-- For bodies written as a sum and a difference, equality of the
covariograms is the four-sum identity for the summands and their
reflections. -/
theorem fourSum_iff_covariogram (hK : Body K) (hL : Body L)
    (sum : K = Q+P) (diff : L = Q + -P) :
    covariogram K = covariogram L ↔ FourSum Q (-Q) P (-P) := by
  have same (C : Set E) : (fun x => LinearEquiv.refl ℝ E x - (0:E)) '' C = C := by
    simp
  have nk : -Q + -P = -K := by rw [sum,neg_add]
  have nl : -Q + P = -L := by rw [diff,neg_add,neg_neg]
  rw [Fibre.affine_iff hK hL (LinearEquiv.refl ℝ E) 0 0,same,same]
  unfold FourSum
  rw [nk,nl,← sum,← diff]
  refine forall_congr' fun w => ?_
  rw [neg_laplace hK.compact,neg_laplace hL.compact]
  exact Iff.rfl

/-- Opposite exposed sections satisfy a cross identity. The two
sections are unrelated and may have empty interior. -/
theorem opposed_cross (k : IsCompact J) (v : Convex ℝ J) (d : Body (Prod.fst '' J))
    (hA : Body A)
    (pair : ∀ w, Fibre.pair (verticalSum J A) w = Fibre.pair (verticalSum J (-A)) w) :
    ∀ᶠ r in residual ℝ, let u := unit2 0 + r • unit2 1
      ∀ x y, strictPeak J u x → strictPeak J (-u) y → ∀ w : Y →L[ℝ] ℂ,
        Fibre.laplace (sec4 J x + A) w * Fibre.laplace (sec4 J y + A) (-w) =
          Fibre.laplace (sec4 J x + -A) w * Fibre.laplace (sec4 J y + -A) (-w) := by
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
  filter_upwards [h] with r prod u x y hx hy w
  dsimp only at prod
  simp only [strictPeak,b] at prod
  have step := prod x y hx hy w
  simp only [verticalSum_section] at step
  exact step

/-- The four-sum identity of the two summands passes to generic
opposite contacts of the base of the second summand. The two sections
play the roles of that summand and its reflection. -/
theorem vertical_cross (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (sum : K = Q+P) (diff : L = Q + -P) {c : X} (v : ∀ p ∈ P, (e p).1 = c)
    (k : IsCompact Q) (cv : Convex ℝ Q) (d : Body (Prod.fst '' (e '' Q)))
    (hA : Body (Prod.snd '' (e '' P))) :
    ∀ᶠ r in residual ℝ, let u := unit2 0 + r • unit2 1
      ∀ x y, strictPeak (e '' Q) u x → strictPeak (e '' Q) (-u) y →
        let A := Prod.snd '' (e '' P)
        FourSum (sec4 (e '' Q) x) (-sec4 (e '' Q) y) A (-A) := by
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
  have cross := opposed_cross (k.image e.continuous)
    (cv.linear_image e.toLinearEquiv.toLinearMap) d hA H
  filter_upwards [cross] with r step u x y hx hy A
  intro w
  have ky := sec4_compact (k.image e.continuous) y
  have kA : IsCompact A := hA.compact
  have e1 : -sec4 (e '' Q) y + -A = -(sec4 (e '' Q) y + A) := (neg_add _ _).symm
  have e2 : -sec4 (e '' Q) y + A = -(sec4 (e '' Q) y + -A) := by rw [neg_add,neg_neg]
  rw [e1,e2,neg_laplace (ky.add kA),neg_laplace (ky.add kA.neg)]
  exact step x y hx hy w

/-- At generic opposite contacts the four section volumes are
multiplicatively balanced. Neither section needs positive area. -/
theorem contact_volumes (hK : Body K) (hL : Body L) (eq : covariogram K = covariogram L)
    (sum : K = Q+P) (diff : L = Q + -P) {c : X} (v : ∀ p ∈ P, (e p).1 = c)
    (k : IsCompact Q) (cv : Convex ℝ Q) (d : Body (Prod.fst '' (e '' Q)))
    (hA : Body (Prod.snd '' (e '' P))) :
    ∀ᶠ r in residual ℝ, let u := unit2 0 + r • unit2 1
      ∀ x y, strictPeak (e '' Q) u x → strictPeak (e '' Q) (-u) y →
        let A := Prod.snd '' (e '' P)
        volume.real (sec4 (e '' Q) x + A) * volume.real (-sec4 (e '' Q) y + -A) =
          volume.real (sec4 (e '' Q) x + -A) * volume.real (-sec4 (e '' Q) y + A) := by
  filter_upwards [vertical_cross hK hL eq sum diff v k cv d hA] with r step u x y hx hy A
  exact (step x y hx hy).volumes

end Matheron.Boundary
