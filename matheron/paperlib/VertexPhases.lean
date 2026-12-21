import SphereFactors
import CapFaces

/-! The separation needed by the rotation argument follows from
vertex phases. The generating set can contain redundant points. -/
open Set Matheron.FourRays
open scoped RealInnerProductSpace Pointwise
noncomputable section
namespace Matheron.DoubleTilt

local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {S V : Set X} {d : X} {r : ℝ} {h : Seminorm ℝ X}

/-- A compact subset of a line is contained in the segment joining
two of its points. Take a pair realizing the diameter. -/
private theorem bracket {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (dim : Module.finrank ℝ E = 2) {d : E} {W : Set E} (k : IsCompact W) (ne : W.Nonempty) (nd : d ≠ 0)
    (level : ∀ z ∈ W, ⟪d,z⟫ = r) :
    ∃ p ∈ W, ∃ q ∈ W, W ⊆ segment ℝ p q := by
  obtain ⟨⟨p,q⟩,⟨hp,hq⟩,max⟩ := (k.prod k).exists_isMaxOn (ne.prod ne)
    (continuous_snd.sub continuous_fst).norm.continuousOn
  have far (u v : E) (hu : u ∈ W) (hv : v ∈ W) : ‖v-u‖ ≤ ‖q-p‖ :=
    max (show (u,v) ∈ W ×ˢ W from ⟨hu,hv⟩)
  refine ⟨p,hp,q,hq,fun z hz => ?_⟩
  by_cases same : q-p = 0
  · have eq := far p z hp hz
    rw [same,norm_zero,norm_le_zero_iff,sub_eq_zero] at eq
    rw [eq]
    exact left_mem_segment ℝ p q
  obtain ⟨t,eq⟩ := SignedCaps.collinear dim nd same
    (by rw [inner_sub_right,level _ hq,level _ hp,sub_self]) (y := z-p)
    (by rw [inner_sub_right,level _ hz,level _ hp,sub_self])
  have test (u : ℝ) (le : ‖u • (q-p)‖ ≤ ‖q-p‖) : -1 ≤ u ∧ u ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs] at le
    exact abs_le.mp ((mul_le_mul_iff_left₀ (norm_pos_iff.mpr same)).mp
      (le.trans_eq (one_mul _).symm))
  have a := test t (by rw [eq]; exact far p z hp hz)
  have b := test (t-1) (by rw [sub_smul,eq,one_smul,sub_sub_sub_cancel_right]; exact far q z hq hz)
  refine ⟨1-t,t,by linarith [a.2],by linarith [b.1],sub_add_cancel _ _,?_⟩
  rw [← sub_add_cancel z p,← eq,sub_smul,one_smul,smul_sub]
  abel

theorem four_of_two_levels (body : Body S) (sym : -S = S) (hull : S = convexHull ℝ V)
    (nd : d ≠ 0) (two : ∀ z ∈ V, ⟪d,z⟫ = r ∨ ⟪d,z⟫ = -r) : FourHull S := by
  let W := S ∩ {z | ⟪d,z⟫ = r}
  have neg {z : X} (hz : z ∈ S) : -z ∈ S := by rw [← sym]; exact neg_mem_neg.mpr hz
  have sub : V ⊆ S := hull.symm ▸ subset_convexHull ℝ V
  have cover (z : X) (hz : z ∈ V) : z ∈ W ∨ -z ∈ W := by
    rcases two z hz with e|e
    · exact .inl ⟨sub hz,e⟩
    exact .inr ⟨neg (sub hz),show ⟪d,-z⟫ = r by rw [inner_neg_right,e,neg_neg]⟩
  have ne : W.Nonempty := by
    have nonempty : V.Nonempty := by
      by_contra! empty
      have inside := body.full
      simp [hull,empty] at inside
    obtain ⟨z,hz⟩ := nonempty
    exact (cover z hz).elim (fun h => ⟨z,h⟩) (fun h => ⟨-z,h⟩)
  have k : IsCompact W := body.compact.inter_right
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
  obtain ⟨p,hp,q,hq,line⟩ := bracket (by simp) k ne nd (r := r) (fun _ hz => hz.2)
  let D : Set X := {p,q,-p,-q}
  let C := convexHull ℝ D
  have inS : D ⊆ S := by
    intro w hw
    simp only [D,mem_insert_iff,mem_singleton_iff] at hw
    rcases hw with rfl|rfl|rfl|rfl
    · exact hp.1
    · exact hq.1
    · exact neg hp.1
    exact neg hq.1
  refine ⟨p,q,Subset.antisymm ?_ (convexHull_min inS body.convex)⟩
  have cv : Convex ℝ C := convex_convexHull _ _
  have incl : W ⊆ C := line.trans (cv.segment_subset (subset_convexHull ℝ D (by simp [D]))
    (subset_convexHull ℝ D (by simp [D])))
  rw [hull]
  apply convexHull_min _ cv
  intro z hz
  rcases cover z hz with a|a
  · exact incl a
  have opp : C ⊆ -C := by
    apply convexHull_min _ cv.neg
    intro w hw
    change -w ∈ C
    apply subset_convexHull ℝ D
    simp only [D,mem_insert_iff,mem_singleton_iff] at hw
    rcases hw with hw|hw|hw|hw <;> simp [D,hw]
  exact neg_mem_neg.mp (opp (incl a))

/-- The projections of all generators are integers of the same parity. -/
def vertexPhases (V : Set X) : Set X :=
  {u | ∃ j : ℤ, ∀ p ∈ V, ∃ k : ℤ, ⟪u,p⟫ = (j:ℝ) + 2*k}

private theorem phase_difference {x y : X} (hx : x ∈ vertexPhases V)
    (hy : y ∈ vertexPhases V) :
    ∃ i : ℤ, ∀ p ∈ V, ∃ a : ℤ, ⟪x-y,p⟫ = (a:ℝ) ∧ a % 2 = i % 2 := by
  obtain ⟨i,u⟩ := hx
  obtain ⟨j,v⟩ := hy
  refine ⟨i-j,?_⟩
  intro p hp
  obtain ⟨k,ek⟩ := u p hp
  obtain ⟨l,el⟩ := v p hp
  let a := i-j + 2*(k-l)
  have eq : ⟪x-y,p⟫ = (a:ℝ) := by
    rw [inner_sub_left,ek,el]
    unfold a
    push_cast
    ring
  exact ⟨a,eq,by unfold a; omega⟩

/-- Separation by one suffices for countability, even for parallelograms. -/
theorem integer_gap (body : Body S) (hull : S = convexHull ℝ V)
    (val : ∀ u, h u = supportValue S 0 u) (pos : ∀ u, u ≠ 0 → 0 < h u)
    (bd : ∀ u, ∀ p ∈ S, |⟪u,p⟫| ≤ h u)
    (x : X) (hx : x ∈ vertexPhases V) (y : X) (hy : y ∈ vertexPhases V) (ne : x ≠ y) :
    1 ≤ h (x-y) := by
  by_contra! small
  obtain ⟨_,ph⟩ := phase_difference hx hy
  have sub : V ⊆ S := hull.symm ▸ subset_convexHull ℝ V
  have cap : S ⊆ {p | ⟪x-y,p⟫ ≤ 0} := by
    rw [hull]
    apply convexHull_min _ (convex_halfSpace_le (innerSL ℝ (x-y)).toLinearMap.isLinear 0)
    intro p hp
    obtain ⟨a,eq,_⟩ := ph p hp
    have lt := (bd (x-y) p (sub hp)).trans_lt small
    rw [eq] at lt
    have int : |a| < 1 := by exact_mod_cast lt
    have b := abs_lt.mp int
    change ⟪x-y,p⟫ ≤ 0
    rw [eq,show a = 0 by omega,Int.cast_zero]
  obtain ⟨p,hp,e,_⟩ := body.max_support 0 (x-y)
  have gt := pos _ (sub_ne_zero.mpr ne)
  rw [val,e,sub_zero] at gt
  exact gt.not_ge (cap hp)

theorem vertex_gap (body : Body S) (sym : -S = S) (hull : S = convexHull ℝ V)
    (bad : ¬ FourHull S) (le : ∀ u, ∀ p ∈ V, |⟪u,p⟫| ≤ h u)
    (x : X) (hx : x ∈ vertexPhases V) (y : X) (hy : y ∈ vertexPhases V) (ne : x ≠ y) :
    2 ≤ h (x-y) := by
  by_contra! small
  obtain ⟨i,ph⟩ := phase_difference hx hy
  apply bad
  apply four_of_two_levels body sym hull (sub_ne_zero.mpr ne) (r := (↑(i%2 : ℤ) : ℝ))
  intro p hp
  obtain ⟨a,eq,parity⟩ := ph p hp
  have lt := (le _ p hp).trans_lt small
  rw [eq] at lt
  have int : |a| < 2 := by exact_mod_cast lt
  have alt : a = i%2 ∨ a = -(i%2) := by
    have b := abs_lt.mp int
    omega
  rw [eq]
  exact_mod_cast alt

/-- The norm used in the rotation lemma is the actual support
function of the symmetric body. -/
theorem support_norm (body : Body S) (sym : -S = S) :
    ∃ h : Seminorm ℝ X, (∀ w, h w = supportValue S 0 w) ∧
      (∀ w, w ≠ 0 → 0 < h w) ∧ ∀ w, ∀ p ∈ S, |⟪w,p⟫| ≤ h w := by
  let H := supportValue S 0
  have bound (u : X) (p : X) (hp : p ∈ S) : |⟪u,p⟫| ≤ H u := by
    have neg : -p ∈ S := by rw [← sym]; exact neg_mem_neg.mpr hp
    have a := body.le_support 0 u hp
    have b := body.le_support 0 u neg
    rw [sub_zero,inner_neg_right] at b
    exact abs_le.mpr ⟨neg_le.mp b,by simpa only [sub_zero] using a⟩
  have sub (u v : X) : H (u+v) ≤ H u + H v := by
    obtain ⟨p,hp,e,_⟩ := body.max_support 0 (u+v)
    unfold H
    rw [e,inner_add_left]
    exact add_le_add (body.le_support _ _ hp) (body.le_support _ _ hp)
  have even (u : X) : H (-u) = H u := by
    have half (v : X) : H (-v) ≤ H v := by
      obtain ⟨p,hp,e,_⟩ := body.max_support 0 (-v)
      unfold H
      rw [e,sub_zero,inner_neg_left]
      exact (neg_le_abs _).trans (bound v p hp)
    exact le_antisymm (half u) (by simpa only [neg_neg] using half (-u))
  have scale (t : ℝ) (u : X) : H (t • u) = ‖t‖ * H u := by
    rcases lt_trichotomy t 0 with lt|rfl|gt
    · rw [Real.norm_eq_abs,abs_of_neg lt,← even (t • u),← neg_smul]
      exact body.support_scale_pos (neg_pos.mpr lt) _
    · obtain ⟨_,_,e,_⟩ := body.max_support 0 0
      simp only [zero_smul,norm_zero,zero_mul,H,e,inner_zero_left]
    rw [Real.norm_of_nonneg gt.le]
    exact body.support_scale_pos gt _
  refine ⟨Seminorm.of H sub scale,fun _ => rfl,?_,bound⟩
  intro u nu
  change 0 < H u
  obtain ⟨p,hp⟩ := body.full
  obtain ⟨t,pt,near⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  let c := t / (2*‖u‖)
  have pc : 0 < c := by unfold c; positivity
  have moved : p + c • u ∈ S := by
    apply near
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg pc.le]
    unfold c
    have n := norm_pos_iff.mpr nu
    field_simp
    linarith
  have a := (abs_le.mp (bound u p (interior_subset hp))).1
  have b := (abs_le.mp (bound u _ moved)).2
  rw [inner_add_right,real_inner_smul_right] at b
  linarith [mul_pos pc (real_inner_self_pos.mpr nu)]

/-- Radial reality and the phase constraint at integer zeros.
`PolygonChord` proves these two conclusions jointly. -/
def ChordZeros (S : Set X) : Prop :=
  ∃ V : Set X, S = convexHull ℝ V ∧
    ∀ w, supportValue S 0 w = 1 →
      (∀ z, radialValue (exponentialTransform S) w z = 0 → (z.re:ℂ) = z) ∧
      ∀ n : ℕ, radialValue (exponentialTransform S) w n = 0 → (n:ℝ) • w ∈ vertexPhases V

local notation "Z" => ((X →L[ℝ] ℂ) → ℂ)

def SingleTail (S : Set X) : Prop :=
  ∀ A B : Z, AnalyticOnNhd ℂ A univ → AnalyticOnNhd ℂ B univ →
    (∀ v, exponentialTransform S v = A v * B v) →
      ∃ D ∈ ({A,B} : Set Z), ∃ w, supportValue S 0 w = 1 ∧
        ∃ N : ℝ, ∀ t : ℝ, N ≤ t → radialValue D w t ≠ 0

theorem ChordZeros.positive_factor (chords : ChordZeros S)
    (body : Body S) (sym : -S = S) (bad : ¬ FourHull S) (tails : SingleTail S) :
    PositiveFactor S := by
  obtain ⟨V,hull,zeros⟩ := chords
  obtain ⟨h,val,pos,bd⟩ := support_norm body sym
  have sub : V ⊆ S := hull.symm ▸ subset_convexHull ℝ V
  have sep := vertex_gap body sym hull bad (h := h) (fun u p hp => bd u p (sub hp))
  refine ⟨h,⟨pos,fun w hw => (zeros w ((val w).symm.trans hw)).1,vertexPhases V,sep,
    fun w hw => (zeros w ((val w).symm.trans hw)).2⟩,?_⟩
  intro A B aa ab eq
  obtain ⟨D,mem,w,hw,cut⟩ := tails A B aa ab eq
  have hD : PositiveCut h D := ⟨w,(val w).trans hw,cut⟩
  rcases mem_insert_iff.mp mem with rfl|e
  · exact .inl hD
  exact .inr ((mem_singleton_iff.mp e) ▸ hD)

theorem polygon_test_of_chords (laws : ∀ S : Set X, Body S → -S = S →
    FiniteHull S → ¬ FourHull S → ChordZeros S ∧ SingleTail S) : PolygonRayTest := by
  apply PolygonPositiveTest.finite_rays
  intro S body sym fin bad
  obtain ⟨chords,tails⟩ := laws S body sym fin bad
  exact chords.positive_factor body sym bad tails

end Matheron.DoubleTilt
