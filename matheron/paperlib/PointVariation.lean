import LineContacts

/-! A planar variation inequality applies to every small Minkowski
increment, with the same phase at the two opposite faces. The size
of the translation is measured separately from the excess area. -/
open Set MeasureTheory Filter Module Matheron.Liu
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "E" => EuclideanSpace ℝ (Fin 6)
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {J : Set (X × Y)} {C : Set Y} {u : X} {s d : Y} {g : Y → ℝ}

/-- A planar integral inequality. Both the translating vector and
the increment set are arbitrary subject to their sum being small. -/
def VariationGain (C : Set Y) (g : Y → ℝ) :=
  ∃ c > (0:ℝ), ∃ δ > (0:ℝ), ∀ U : Set Y, IsCompact U → Convex ℝ U → U.Nonempty →
    ∀ s : Y, (∀ b ∈ U, ‖s+b‖ < δ) →
      c * (volume.real (U+C) - volume.real C) ≤ ∫ z in U+C, g (z+s)

/-- A single direction is enough. Its choice must precede the
selection of a common zero, which can occur in any band. -/
def VariationTest (C : Set Y) :=
  ∃ ξ : Y →L[ℝ] ℝ, (∃ p ∈ C, ∃ q ∈ C, ξ p ≠ ξ q) ∧
    ∀ z : ℂ, (∫ x in C, Complex.exp (z * ξ x)) = 0 →
      ∃ L : ℂ →L[ℝ] ℝ, VariationGain C (fun x => L (Complex.exp (z * ξ x)))

omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
private theorem small_shifts (face : tightFace J C u s) (base : Body (Prod.fst '' J))
    (k : IsCompact J) (kc : IsCompact C) (nc : C.Nonempty) {δ : ℝ} (hd : 0 < δ) :
    ∃ a < base.support 0 u, ∀ x ∈ Prod.fst '' J, a < ⟪u,x⟫ →
      ∀ r : Y, shifted C r ⊆ sliceAt J x → ‖s-r‖ < δ := by
  let H := copyGraph J C ∩ {p : X × Y | δ ≤ ‖s-p.2‖}
  have kh : IsCompact H := (copyGraph_compact k nc).inter_right
    (isClosed_le continuous_const (continuous_const.sub continuous_snd).norm)
  have gap (p : X × Y) (hp : p ∈ H) : ⟪u,p.1⟫ < base.support 0 u := by
    obtain ⟨z,hz⟩ := nc
    have hx : p.1 ∈ Prod.fst '' J := ⟨_,hp.1 z hz,rfl⟩
    have le := base.le_support 0 u hx
    rw [sub_zero] at le
    refine le.lt_of_ne fun e => ?_
    have eq : p.2 = s := by
      apply shift_unique kc ⟨z,hz⟩
      rw [← face _ hx e]
      rintro _ ⟨y,hy,rfl⟩
      exact hp.1 y hy
    exact hd.not_ge (by simpa only [mem_ofPred_eq,eq,sub_self,norm_zero] using hp.2)
  obtain ⟨a,ha,bd⟩ : ∃ a < base.support 0 u, ∀ p ∈ H, ⟪u,p.1⟫ ≤ a := by
    by_cases ne : H.Nonempty
    · obtain ⟨p,hp,m⟩ := kh.exists_isMaxOn ne
        ((innerSL ℝ u).continuous.comp continuous_fst).continuousOn
      exact ⟨_,gap p hp,fun _ h => m h⟩
    exact ⟨_,sub_lt_self _ zero_lt_one,fun p hp => (ne ⟨p,hp⟩).elim⟩
  refine ⟨a,ha,fun x _ ax r sub => lt_of_not_ge fun h => ax.not_ge ?_⟩
  exact bd (x,r) ⟨fun z hz => sub ⟨z,hz,rfl⟩,h⟩

private theorem gain_at_face (gain : VariationGain C g)
    (base : Body (Prod.fst '' J)) (k : IsCompact J) (kc : IsCompact C) (nc : C.Nonempty)
    (inc : ∀ x ∈ Prod.fst '' J, ∃ U : Set Y, IsCompact U ∧ Convex ℝ U ∧ U.Nonempty ∧
      sliceAt J x = U+C)
    (face : tightFace J C u s) (mass : detectable J C u) (cg : Continuous g) :
    ∃ a > (0:ℝ), ∀ᶠ t in atTop, a ≤ t * sectionMean J u s g t := by
  obtain ⟨c,hc,δ,hd,bound⟩ := gain
  obtain ⟨a,ha,small⟩ := small_shifts face base k kc nc hd
  obtain ⟨b,hb,bd⟩ := mass
  refine ⟨_,half_pos (mul_pos hc hb),tilted_lower_local (u := u) base
    (excessMass_integrable k C) (sectionTest_integrable k s cg) ha hc hb ?_ bd⟩
  intro x hx ax
  obtain ⟨U,ku,vu,nu,eq⟩ := inc x hx
  rw [excessMass,sectionTest,eq]
  apply bound U ku vu nu s
  intro y hy
  rw [← sub_neg_eq_add]
  apply small x hx ax (-y)
  rw [eq]
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨y,hy,z,hz,by change y+z = z - -y; rw [sub_neg_eq_add,add_comm]⟩

theorem VariationTest.exclude (test : VariationTest C)
    (lines : LineCancellations C J) (base : Body (Prod.fst '' J))
    (k : IsCompact J) (kc : IsCompact C) (nc : C.Nonempty)
    (inc : ∀ x ∈ Prod.fst '' J, ∃ U : Set Y, IsCompact U ∧ Convex ℝ U ∧ U.Nonempty ∧
      sliceAt J x = U+C)
    (all : fits J C) (plus : tightFace J C u s) (minus : tightFace J C (-u) d)
    (mass : ∀ v, detectable J C v) : False := by
  obtain ⟨ξ,sep,ok⟩ := test
  obtain ⟨z,cancel⟩ := lines u C s d kc all plus minus ξ sep
  have zero := cancel.template_zero base k kc all plus minus
  obtain ⟨L,gain⟩ := ok z zero
  have paired := cancel.test k kc zero L
  obtain ⟨a,ha,pa⟩ := gain_at_face gain base k kc nc inc plus (mass u) paired.cont
  obtain ⟨b,hb,pb⟩ := gain_at_face gain base k kc nc inc minus (mass (-u)) paired.cont
  apply (add_pos ha hb).not_ge
  apply ge_of_tendsto paired.paired
  filter_upwards [pa,pb] with t ta tb
  rw [mul_add]
  exact add_le_add ta tb

end Matheron.Boundary
