import CornerVolume

/-! Only countably many points have a normal cone with nonempty
interior. At any one of these points a generic supporting slope lies
inside the cone. All other contacts have a unique normal line. -/
open Set MeasureTheory Filter Metric Matheron.Contact Matheron.Liu
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
variable {D : Set X} {J : Set (X × Y)} {x u : X}

private theorem sharp_of_local (h : ∀ᶠ w in 𝓝 u, supportsAt D x w) : sharpContact D x u := by
  obtain ⟨ε,p,near⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨ε/2,by positivity,fun y hy => ?_⟩
  by_cases eq : y = x
  · simp [eq]
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr eq)
  let a := (ε/2)/‖y-x‖
  have ap : 0 < a := by unfold a; positivity
  have e : a * ‖y-x‖ = ε/2 := div_mul_cancel₀ _ pos.ne'
  have close : dist (u + a • (y-x)) u < ε := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ap.le,e]
    exact half_lt_self p
  have sup := near close y hy
  have le : ⟪u + a • (y-x),y-x⟫ ≤ 0 := by rw [inner_sub_right]; exact sub_nonpos.mpr sup
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,pow_two,← mul_assoc,e] at le
  linarith only [le]

/-- Base points whose normal cone has interior in the plane. -/
def corners (D : Set X) :=
  {x ∈ D | (interior {w | supportsAt D x w}).Nonempty}

theorem countable_corners (D : Set X) : (corners D).Countable := by
  have dis : (corners D).PairwiseDisjoint (fun x => interior {w | supportsAt D x w}) := by
    intro x hx y hy ne
    apply Set.disjoint_left.mpr
    intro u hu hv
    obtain ⟨c,pc,ineq⟩ := sharp_of_local (D := D) (x := x) (u := u)
      (mem_interior_iff_mem_nhds.mp hu)
    have neg := (ineq y hy.1).trans_lt (mul_neg_of_neg_of_pos (neg_lt_zero.mpr pc)
      (norm_pos_iff.mpr (sub_ne_zero.mpr ne.symm)))
    rw [inner_sub_right] at neg
    have sup : supportsAt D y u := interior_subset hv
    exact (not_lt.mpr (sup x hx.1)) (sub_neg.mp neg)
  exact dis.countable_of_isOpen (fun _ _ => isOpen_interior) (fun _ h => h.2)

theorem corner_of_irregular {b r : ℝ} (hb : b ≠ 0) (hx : x ∈ D)
    (hu : supportsAt D x (b • (unit2 0 + r • unit2 1)))
    (bad : ¬ regularContact D x (b • (unit2 0 + r • unit2 1))) : x ∈ corners D := by
  unfold regularContact at bad
  push Not at bad
  obtain ⟨a,ma,ha,no⟩ := bad
  let m := b • (unit2 0 + r • unit2 1)
  have m0 : m 0 = b := by simp [m,unit2]
  have m1 : m 1 = b*r := by simp [m,unit2]
  have det : a 1 - r * a 0 ≠ 0 := by
    intro e
    have eq : a = (a 0/b) • m := by
      ext j
      fin_cases j <;> simp [m0,m1,sub_eq_zero.mp e] <;> field_simp
    have nz : a 0/b ≠ 0 := by
      intro z
      rw [z,zero_smul] at eq
      simp [eq] at ma
    exact no _ nz eq
  let A (w : X) := (w 1 - r*w 0) / (a 1 - r*a 0)
  let B (w : X) := (w 0 - A w*a 0)/b
  have ae : A (m+a) = 1 := by
    simp only [A,PiLp.add_apply,m0,m1]
    rw [show b*r + a 1 - r*(b + a 0) = a 1 - r*a 0 by ring,div_self det]
  have be : B (m+a) = 1 := by simp [B,ae,m0,div_self hb]
  have ca : Continuous A := by unfold A; fun_prop
  have cb : Continuous B := by unfold B; fun_prop
  refine ⟨hx,m+a,mem_interior_iff_mem_nhds.mpr ?_⟩
  have ap : ∀ᶠ w in 𝓝 (m+a), 0 < A w := (ca.tendsto _).eventually (lt_mem_nhds (by rw [ae];exact zero_lt_one))
  have bp : ∀ᶠ w in 𝓝 (m+a), 0 < B w := (cb.tendsto _).eventually (lt_mem_nhds (by rw [be];exact zero_lt_one))
  filter_upwards [ap,bp] with w pa pb
  have eq : w = B w • m + A w • a := by
    ext j
    fin_cases j
    · change w 0 = B w * m 0 + A w * a 0
      rw [m0,show B w * b = w 0 - A w*a 0 from div_mul_cancel₀ _ hb,sub_add_cancel]
    · change w 1 = B w * m 1 + A w * a 1
      rw [m1,← mul_assoc,show B w * b = w 0 - A w*a 0 from div_mul_cancel₀ _ hb]
      have h : A w * (a 1 - r*a 0) = w 1 - r*w 0 := div_mul_cancel₀ _ det
      linarith only [h]
  change supportsAt D x w
  intro y hy
  rw [eq]
  simpa only [m,inner_add_left,real_inner_smul_left] using
    add_le_add (mul_le_mul_of_nonneg_left (hu y hy) pb.le)
      (mul_le_mul_of_nonneg_left (ha y hy) pa.le)

theorem generic_contact (D : Set X) :
    ∀ᶠ r in residual ℝ, ∀ b : ℝ, b ≠ 0 → ∀ x ∈ D,
      let u := b • (unit2 0 + r • unit2 1)
      supportsAt D x u → regularContact D x u ∨ sharpContact D x u := by
  let : Countable (corners D) := (countable_corners D).to_subtype
  have all : ∀ᶠ r in residual ℝ, ∀ x : corners D, ∀ b : ℝ, b ≠ 0 →
      hitsLevel D {x.val} (b • (unit2 0 + r • unit2 1)) →
      ∀ᶠ u in 𝓝 (b • (unit2 0 + r • unit2 1)), hitsLevel D {x.val} u :=
    eventually_countable_forall.mpr fun _ => generic_level D isCompact_singleton
  filter_upwards [all] with r hr b nb x hx u hu
  by_cases reg : regularContact D x u
  · exact Or.inl reg
  have corner := corner_of_irregular nb hx hu reg
  right
  apply sharp_of_local
  filter_upwards [hr ⟨x,corner⟩ b nb ⟨x,rfl,hu⟩] with w hw
  simpa only [hitsLevel,mem_singleton_iff,exists_eq_left] using hw

private theorem compare_coord {y : X} {j : Fin 2} {q : ℝ}
    (hy : y ∈ D) (my : supportsAt D y u)
    (near : ∀ᶠ w in 𝓝 u, hitsLevel D {z ∈ D | z j ≤ q} w) :
    y j ≤ q := by
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have lim : Tendsto (fun t : ℝ => u + t • unit2 j) (𝓝[>] 0) (𝓝 u) := by
    simpa using (show Continuous (fun t : ℝ => u + t • unit2 j) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  obtain ⟨t,pt,z,⟨hz,zq⟩,support⟩ := (pos.and (lim.eventually near)).exists
  have cmp := support y hy
  simp only [inner_add_left,real_inner_smul_left] at cmp
  have coord (a : X) : ⟪unit2 j,a⟫ = a j := by simp [unit2]
  rw [coord,coord] at cmp
  apply le_trans _ zq
  apply le_of_mul_le_mul_left _ pt
  linarith only [cmp,my z hz]

theorem generic_exposed (hD : Body D) :
    ∀ᶠ r in residual ℝ, ∀ b : ℝ, b ≠ 0 →
      let u := b • (unit2 0 + r • unit2 1)
      ∃ x ∈ D, supportsAt D x u ∧ ∀ y ∈ D, ⟪u,y⟫ = hD.support 0 u → y = x := by
  have tests : ∀ᶠ r in residual ℝ, ∀ j : Fin 2, ∀ q : ℚ, ∀ b : ℝ, b ≠ 0 →
      hitsLevel D {z ∈ D | z j ≤ q} (b • (unit2 0 + r • unit2 1)) →
      ∀ᶠ u in 𝓝 (b • (unit2 0 + r • unit2 1)), hitsLevel D {z ∈ D | z j ≤ q} u :=
    eventually_countable_forall.mpr fun j => eventually_countable_forall.mpr fun q =>
      generic_level D (hD.compact.inter_right
        (isClosed_le (show Continuous (fun z : X => z j) by fun_prop) continuous_const))
  filter_upwards [tests] with r hr b nb u
  obtain ⟨x,hx,maxi⟩ := hD.compact.exists_isMaxOn (hD.full.mono interior_subset)
    (innerSL ℝ u).continuous.continuousOn
  have sup : supportsAt D x u := fun _ h => maxi h
  have cmp (x y : X) (hx : x ∈ D) (hy : y ∈ D) (mx : supportsAt D x u)
      (my : supportsAt D y u) (j : Fin 2) : y j ≤ x j := by
    by_contra! lt
    obtain ⟨q,qx,qy⟩ := exists_rat_btwn lt
    exact (not_le.mpr qy) (compare_coord hy my (hr j q b nb ⟨x,⟨hx,qx.le⟩,mx⟩))
  refine ⟨x,hx,sup,fun y hy ey => ?_⟩
  have my : supportsAt D y u := by
    intro z hz
    rw [ey]
    simpa [Body.support] using hD.le_support 0 u hz
  ext j
  exact le_antisymm (cmp x y hx hy sup my j) (cmp y x hy hx my sup j)


/-- For generic slopes the exposure and the volume limit hold together
for every nonzero real multiple, including both orientations. -/
theorem generic_section_mean (k : IsCompact J) (v : Convex ℝ J) (hD : Body (Prod.fst '' J)) :
    ∀ᶠ r in residual ℝ, ∀ b : ℝ, b ≠ 0 →
      let u := b • (unit2 0 + r • unit2 1)
      ∃ x ∈ Prod.fst '' J, (∀ y ∈ Prod.fst '' J, ⟪u,y⟫ = hD.support 0 u → y = x) ∧
        Tendsto (tiltedMean (Prod.fst '' J) u (fibreVolume J)) atTop (𝓝 (fibreVolume J x)) := by
  filter_upwards [generic_exposed hD,generic_contact (Prod.fst '' J),generic_volume_mean k v hD]
    with r exp dich reg b nb u
  obtain ⟨x,hx,sup,face⟩ := exp b nb
  refine ⟨x,hx,face,?_⟩
  rcases dich b nb x hx sup with h|h
  · exact reg b nb x hx face h
  · exact sharp_volume_mean k v hD hx h

end Matheron.Boundary
