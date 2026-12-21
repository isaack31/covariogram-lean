import InteriorCopies
import FaceTilt

/-! A common linear measurement detects a nonzero tilted excess even when
the template has zero volume. Its lower bound is of order 1/s. -/
open Set MeasureTheory Filter Matheron.Contact Matheron.Boundary
open scoped Topology RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.Liu

local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
variable {J : Set (X × Y)} {T : Set Y} {f : Y →L[ℝ] ℝ}

def linearWidth (f : Y →L[ℝ] ℝ) (T : Set Y) : ℝ :=
  sSup ((fun z : Y × Y => f z.1 - f z.2) '' (T ×ˢ T))

def widthExcess (J : Set (X × Y)) (T : Set Y) (f : Y →L[ℝ] ℝ) (x : X) :=
  max 0 (linearWidth f (sec4 J x) - linearWidth f T)

private theorem attained (kt : IsCompact T) (nt : T.Nonempty) (f : Y →L[ℝ] ℝ) :
    ∃ p ∈ T, ∃ q ∈ T, linearWidth f T = f p - f q := by
  let g (z : Y × Y) := f z.1 - f z.2
  obtain ⟨⟨p,q⟩,hp,h⟩ := (kt.prod kt).exists_isMaxOn (nt.prod nt)
    (show Continuous g by fun_prop).continuousOn
  exact ⟨p,hp.1,q,hp.2,(show IsGreatest (g '' (T ×ˢ T)) (g (p,q)) from
    ⟨mem_image_of_mem _ hp,by rintro _ ⟨z,hz,rfl⟩; exact h hz⟩).csSup_eq⟩

private theorem le_width (kt : IsCompact T) {p q : Y} (hp : p ∈ T) (hq : q ∈ T) :
    f p - f q ≤ linearWidth f T := by
  exact le_csSup ((kt.prod kt).image
    (show Continuous (fun z : Y × Y => f z.1 - f z.2) by fun_prop)).bddAbove
    ⟨(p,q),⟨hp,hq⟩,rfl⟩

theorem WidthGap.le_excess {x : X} {d : ℝ} (h : WidthGap J T f x d)
    (k : IsCompact J) (kt : IsCompact T) (nt : T.Nonempty) :
    d ≤ widthExcess J T f x := by
  obtain ⟨p,hp,q,hq,le⟩ := h
  obtain ⟨u,hu,v,hv,e⟩ := attained kt nt f
  apply le_max_of_le_right
  linarith only [e,le u hu v hv,le_width (f := f) (sec4_compact k x) hp hq]

theorem width_superlevel (k : IsCompact J) (T : Set Y) (f : Y →L[ℝ] ℝ)
    (c : ℝ) (hc : 0 < c) : IsCompact {x | x ∈ Prod.fst '' J ∧ c ≤ widthExcess J T f x} := by
  let H := (J ×ˢ J) ∩ {p | p.1.1 = p.2.1} ∩
    {p | c + linearWidth f T ≤ f p.1.2 - f p.2.2}
  have compact : IsCompact H := ((k.prod k).inter_right
    (isClosed_eq (by fun_prop) (by fun_prop))).inter_right (isClosed_le (by fun_prop) (by fun_prop))
  convert compact.image (show Continuous (fun p : (X × Y) × X × Y => p.1.1) by fun_prop) using 1
  ext x
  constructor
  · rintro ⟨⟨⟨a,y⟩,hy,rfl⟩,h⟩
    obtain ⟨p,hp,q,hq,e⟩ := attained (sec4_compact k a) ⟨y,hy⟩ f
    have le := (le_max_iff.mp h).resolve_left hc.not_ge
    rw [e] at le
    exact ⟨((a,p),(a,q)),⟨⟨⟨hp,hq⟩,rfl⟩,le_sub_iff_add_le.mp le⟩,rfl⟩
  · rintro ⟨⟨⟨a,p⟩,⟨b,q⟩⟩,⟨⟨⟨hp,hq⟩,eq⟩,h⟩,rfl⟩
    change a = b at eq
    subst b
    exact ⟨⟨(a,p),hp,rfl⟩,le_max_of_le_right (le_sub_iff_add_le.mpr
      (le_trans h (le_width (sec4_compact k a) hp hq)))⟩

private theorem integrable_width (k : IsCompact J) (T : Set Y) (f : Y →L[ℝ] ℝ) :
    IntegrableOn (widthExcess J T f) (Prod.fst '' J) := by
  let D := Prod.fst '' J
  let F := D.indicator (widthExcess J T f)
  have kd : IsCompact D := k.image continuous_fst
  have usc : UpperSemicontinuous F := by
    rw [upperSemicontinuous_iff_isClosed_preimage]
    intro c
    by_cases hc : 0 < c
    · rw [show F ⁻¹' Ici c = {x | x ∈ D ∧ c ≤ widthExcess J T f x} by
        ext x
        by_cases hx : x ∈ D <;> simp [F,hx,hc.not_ge]]
      exact (width_superlevel k T f c hc).isClosed
    rw [show F ⁻¹' Ici c = univ by
      apply eq_univ_of_forall
      intro x
      exact (le_of_not_gt hc).trans (indicator_nonneg (fun _ _ => le_max_left _ _) _)]
    exact isClosed_univ
  obtain ⟨M,bd⟩ := (usc.upperSemicontinuousOn D).bddAbove_of_isCompact kd
  apply (integrable_indicator_iff kd.measurableSet).mp
  refine Integrable.mono' (integrableOn_const (C := M) kd.measure_lt_top.ne |>
    fun i => i.integrable_indicator kd.measurableSet) usc.measurable.aestronglyMeasurable ?_
  filter_upwards with x
  by_cases hx : x ∈ D
  · have h : 0 ≤ F x := indicator_nonneg (fun _ _ => le_max_left _ _) _
    rw [Real.norm_of_nonneg h,indicator_of_mem hx]
    exact bd (mem_image_of_mem _ hx)
  simp [hx]

theorem StrictCopy.tilted_width {n : X} (copy : StrictCopy J T n)
    (k : IsCompact J) (kt : IsCompact T) (base : Body (Prod.fst '' J)) (f : Y →L[ℝ] ℝ) :
    Tendsto (tiltedMean (Prod.fst '' J) n (widthExcess J T f)) atTop (𝓝 0) := by
  refine tilted_face_limit base n (integrable_width k T f) (fun _ _ => le_max_left _ _)
    (width_superlevel k T f) ?_
  obtain ⟨a,b,ha,peak,eq⟩ := copy
  intro x hx support
  have le := base.le_support 0 n ha
  change ⟪n,x⟫ = supportValue (Prod.fst '' J) 0 n at support
  rw [sub_zero,← support] at le
  have ex := peak x hx le
  subst x
  obtain ⟨⟨u,y⟩,hy,h⟩ := ha
  have ne : (sec4 J a).Nonempty := ⟨y,by rw [← h]; exact hy⟩
  obtain ⟨p,hp,q,hq,e⟩ := attained (sec4_compact k a) ne f
  rw [eq] at hp hq
  obtain ⟨m,hm,rfl⟩ := hp
  obtain ⟨s,hs,rfl⟩ := hq
  rw [widthExcess,e]
  simp only [map_sub]
  exact max_le le_rfl (by linarith only [le_width (f := f) kt hm hs])

theorem tilted_width_lower (k : IsCompact J) (v : Convex ℝ J) (base : Body (Prod.fst '' J))
    (kt : IsCompact T) (vt : Convex ℝ T) (nt : T.Nonempty)
    (all : ∀ x ∈ Prod.fst '' J, ∃ c : Y, (fun u => u-c) '' T ⊆ sec4 J x)
    {a : X} {b : Y} (ha : a ∈ Prod.fst '' J) (strict : (fun u => u-b) '' T ⊂ sec4 J a) :
    ∃ (f : Y →L[ℝ] ℝ) (c : ℝ), 0 < c ∧
      ∀ n : X, ‖n‖ ≤ 1 → ∀ s : ℝ, 2 ≤ s →
        c ≤ s * tiltedMean (Prod.fst '' J) n (widthExcess J T f) s := by
  obtain ⟨f,ε,he,gain⟩ := width_gain v kt vt nt all strict
  obtain ⟨c,hc,bd⟩ := uniform_tilted_lower base (integrable_width k T f)
    (fun _ _ => le_max_left _ _) ha he
    (fun x hx t ht ht' => (gain x hx t ⟨ht,ht'⟩).le_excess k kt nt)
    (isCompact_closedBall (0:X) 1) (Metric.nonempty_closedBall.mpr zero_le_one)
  exact ⟨f,c,hc,fun n hn => bd n (by simpa using hn)⟩

local notation "E" => EuclideanSpace ℝ (Fin 6)

/-- A single width measurement works for every tilt. At a strict copy
its tilted excess tends to zero, but it cannot be o(1/s). -/
theorem GenericCopies.tilted_width {K P Q : Set E} {e : E ≃L[ℝ] (X × Y)}
    (gen : GenericCopies (e '' P) T) (hK : Body K) (sum : K = P+Q)
    (k : IsCompact P) (v : Convex ℝ P) (rank : Module.finrank ℝ (directions Q) = 4)
    (ker : ∀ z, (e z).1 = 0 ↔ z ∈ directions Q)
    (kt : IsCompact T) (vt : Convex ℝ T) (nt : T.Nonempty) (no : ¬ Splits K) :
    ∃ (f : Y →L[ℝ] ℝ) (c : ℝ), 0 < c ∧ ∀ n : X,
      let m := tiltedMean (Prod.fst '' (e '' P)) n (widthExcess (e '' P) T f)
      (‖n‖ ≤ 1 → ∀ s : ℝ, 2 ≤ s → c ≤ s * m s) ∧
      (StrictCopy (e '' P) T n → Tendsto m atTop (𝓝 0)) := by
  let p := (LinearMap.fst ℝ X Y).comp e.toLinearEquiv.toLinearMap
  have base : Body (Prod.fst '' (e '' P)) := by
    rw [image_image]
    exact projected_body hK sum k v rank (show LinearMap.ker p = directions Q from
      SetLike.ext fun z => ker z)
  have kc := k.image e.continuous
  have vc : Convex ℝ (e '' P) := v.linear_image e.toLinearEquiv.toLinearMap
  obtain ⟨a,ha⟩ := base.full
  obtain ⟨b,strict⟩ := gen.strict_interior hK sum k v rank ker kt vt nt no a ha
  obtain ⟨f,c,hc,gain⟩ := tilted_width_lower kc vc base kt vt nt
    ((gen.contacts kc).1.everywhere kc vc nt) (interior_subset ha) strict
  exact ⟨f,c,hc,fun n => ⟨gain n,fun cp => cp.tilted_width kc kt base f⟩⟩

/-- It suffices to find one sequence of directions per linear measurement.
The directions need not converge, and can vary as the tilt grows. -/
theorem GenericCopies.splits_of_width_decay {K P Q : Set E} {e : E ≃L[ℝ] (X × Y)}
    (gen : GenericCopies (e '' P) T) (hK : Body K) (sum : K = P+Q)
    (k : IsCompact P) (v : Convex ℝ P) (rank : Module.finrank ℝ (directions Q) = 4)
    (ker : ∀ z, (e z).1 = 0 ↔ z ∈ directions Q)
    (kt : IsCompact T) (vt : Convex ℝ T) (nt : T.Nonempty)
    (small : ∀ f : Y →L[ℝ] ℝ, ∃ (n : ℕ → X) (s : ℕ → ℝ),
      (∀ j, ‖n j‖ ≤ 1) ∧ Tendsto s atTop atTop ∧
      Tendsto (fun j => s j * tiltedMean (Prod.fst '' (e '' P)) (n j)
        (widthExcess (e '' P) T f) (s j)) atTop (𝓝 0)) : Splits K := by
  by_contra no
  obtain ⟨f,c,hc,bound⟩ := gen.tilted_width hK sum k v rank ker kt vt nt no
  obtain ⟨n,s,unit,large,lim⟩ := small f
  apply hc.not_ge
  apply ge_of_tendsto lim
  filter_upwards [large.eventually (eventually_ge_atTop (2:ℝ))] with j hj
  exact (bound _).1 (unit j) (s j) hj

end Matheron.Liu
