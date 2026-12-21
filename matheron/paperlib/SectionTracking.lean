import JointWeights
import HausdorffLaplace
import SingleContact
import MixedCaps

/-! Marginal concentration of the two section maps suffices. At an
exposed point, ordinary relative continuity is already enough. -/

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)

open Matheron.Boundary
variable {I J : Set (X × X)} {u v : X}

open Metric TopologicalSpace
variable {A B : Set X} {r : ℝ}

def Close (A B : Set X) (r : ℝ) :=
  (∀ a ∈ A, ∃ b ∈ B, dist a b < r) ∧ (∀ b ∈ B, ∃ a ∈ A, dist b a < r)

/-- For each tolerance the bad sections have an integrable majorant
whose mass under the marginal tilt tends to zero. -/
def Tracks (I : Set (X × X)) (u : X) (A : Set X) :=
  ∀ r : ℝ, 0 < r → ∃ f : X → ℝ, Vanishing (base I) u f ∧ (∀ x ∈ base I, 0 ≤ f x) ∧
    ∀ x ∈ base I, f x < 1 → Close (sliceAt I x) A r

theorem tracks_of_caps (d : Body (base I))
    (cap : ∀ r : ℝ, 0 < r → ∃ a < d.support 0 u,
      ∀ x ∈ base I, a < ⟪u,x⟫ → Close (sliceAt I x) A r) : Tracks I u A := by
  intro r pr
  obtain ⟨a,ha,h⟩ := cap r pr
  let S := {x : X | ⟪u,x⟫ ≤ a}
  have ms : MeasurableSet S := (isClosed_le (innerSL ℝ u).continuous continuous_const).measurableSet
  let f := S.indicator (fun _ => (1:ℝ))
  have hi : IntegrableOn f (base I) :=
    ((continuous_const (y := (1:ℝ))).continuousOn.integrableOn_compact d.compact).indicator ms
  refine ⟨f,⟨hi,?_⟩,fun x _ => indicator_nonneg (fun _ _ => zero_le_one) _,fun x hx lt => h x hx ?_⟩
  · have off : ∀ x ∈ base I, a < ⟪u,x⟫ → f x = 0 :=
      fun x _ hlt => indicator_of_notMem (show x ∉ S from not_le.mpr hlt) _
    simpa only [pow_zero,one_mul] using tilted_away_pow 0 d hi ha off
  · exact lt_of_not_ge fun mem => lt.ne (indicator_of_mem (show x ∈ S from mem) _)

theorem tracks_of_exposed (d : Body (base I)) {z : X}
    (face : ∀ x ∈ base I, ⟪u,x⟫ = d.support 0 u → x = z)
    (cts : ∀ r : ℝ, 0 < r → ∀ᶠ x in 𝓝[base I] z, Close (sliceAt I x) A r) : Tracks I u A := by
  refine tracks_of_caps d fun r pr => ?_
  obtain ⟨δ,pδ,inside⟩ := Metric.mem_nhdsWithin_iff.mp (cts r pr)
  by_cases ne : (base I \ ball z δ).Nonempty
  · obtain ⟨x,hx,max⟩ := (d.compact.diff isOpen_ball).exists_isMaxOn ne
      (innerSL ℝ u).continuous.continuousOn
    have le := d.le_support 0 u hx.1
    rw [sub_zero] at le
    refine ⟨⟪u,x⟫,lt_of_le_of_ne le (fun eq => hx.2 ?_),fun y hy gt => inside ⟨?_,hy⟩⟩
    · rw [face x hx.1 eq]
      exact mem_ball_self pδ
    exact by_contra fun no => gt.not_ge (max (show y ∈ base I \ ball z δ from ⟨hy,no⟩))
  exact ⟨_,sub_one_lt (d.support 0 u),fun y hy _ =>
    inside ⟨by_contra (fun no => ne ⟨y,hy,no⟩),hy⟩⟩

private theorem close_add {P Q : Set X} (p : Close P A r) (q : Close Q B r) :
    Close (P+Q) (A+B) (r+r) := by
  have one {S T' U V : Set X} (h : ∀ x ∈ S, ∃ a ∈ U, dist x a < r)
      (g : ∀ y ∈ T', ∃ b ∈ V, dist y b < r) :
      ∀ z ∈ S+T', ∃ w ∈ U+V, dist z w < r+r := by
    rintro z ⟨x,hx,y,hy,rfl⟩
    obtain ⟨a,ha,la⟩ := h x hx
    obtain ⟨b,hb,lb⟩ := g y hy
    exact ⟨a+b,add_mem_add ha hb,(dist_add_add_le _ _ _ _).trans_lt (add_lt_add la lb)⟩
  exact ⟨one p.1 q.1,one p.2 q.2⟩

private abbrev Family := {S : NonemptyCompacts X // Convex ℝ (S : Set X)}

private def pack (k : IsCompact A) (c : Convex ℝ A) (n : A.Nonempty) : Family :=
  ⟨⟨⟨A,k⟩,n⟩,c⟩

private theorem small_change (a : Body A) (w : X) {ε : ℝ} (pε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ P : Set X, IsCompact P → Convex ℝ P → P.Nonempty →
      Close P A (r+r) → |laplace P w - laplace A w| < ε := by
  let L : Family → ℝ := fun S => laplace (S.val : Set X) w
  have ct : Continuous L := by
    have c := continuous_laplace_add (fun S : Family => S.val) continuous_subtype_val
      (fun S => S.property) (isCompact_singleton (x := (0:X))) (convex_singleton _)
      (Complex.ofRealCLM.comp (innerSL ℝ w))
    convert Complex.continuous_re.comp c using 1
    ext1 S
    change laplace (S.val : Set X) w = (exponentialTransform ((S.val : Set X) + {(0:X)}) _).re
    rw [show (S.val : Set X) + {(0:X)} = (S.val : Set X) from add_zero _,SignedCaps.real_tilt,
      Complex.ofReal_re]
  obtain ⟨δ,pδ,h⟩ := Metric.continuousAt_iff.mp
    (ct.continuousAt (x := pack a.compact a.convex (a.full.mono interior_subset))) ε pε
  refine ⟨δ/3,by positivity,fun P k c n close => ?_⟩
  rw [← Real.dist_eq]
  refine h (x := pack k c n) ?_
  change hausdorffDist P A < δ
  exact (hausdorffDist_le_of_mem_dist (show 0 ≤ δ/3+δ/3 by positivity)
    (fun x hx => (close.1 x hx).imp fun _ h => ⟨h.1,h.2.le⟩)
    (fun x hx => (close.2 x hx).imp fun _ h => ⟨h.1,h.2.le⟩)).trans_lt (by linarith)

private theorem slice_ne {x : X} (hx : x ∈ base I) : (sliceAt I x).Nonempty := by
  obtain ⟨⟨p,q⟩,hp,rfl⟩ := hx
  exact ⟨q,hp⟩

theorem independent_limit (k : IsCompact I) (l : IsCompact J)
    (ci : Convex ℝ I) (cj : Convex ℝ J) (d : Body (base I)) (e : Body (base J))
    (h : Tracks I u A) (g : Tracks J v B) (a : Body (A+B)) (w : X)
    {ι : Type*} {L : Filter ι} {ρ σ : ι → ℝ} (p : Tendsto ρ L atTop) (q : Tendsto σ L atTop) :
    Tendsto (fun t => mean (base I) (base J) (ρ t • u) (σ t • v) (sectionValue I J w))
      L (𝓝 (laplace (A+B) w)) := by
  refine mean_limit d e (fun s t => (weighted_fubini k l s t w).1) ?_ p q
  intro ε pε
  obtain ⟨r,pr,small⟩ := small_change a w pε
  obtain ⟨f,hf,nf,cf⟩ := h r pr
  obtain ⟨m,hm,nm,cm⟩ := g r pr
  obtain ⟨M,pm,b⟩ := section_bound k l w
  let C := M + |laplace (A+B) w|
  have nn : 0 ≤ C := by unfold C; positivity
  refine ⟨_,_,hf.scale C,hm.scale C,fun x hx y hy => ?_⟩
  have nfx := mul_nonneg nn (nf x hx)
  have nmy := mul_nonneg nn (nm y hy)
  have bad : |sectionValue I J w (x,y) - laplace (A+B) w| ≤ C :=
    (abs_sub _ _).trans (add_le_add_left (b x y) _)
  by_cases fx : f x < 1
  · by_cases my : m y < 1
    · have good := small _ ((sliceAt_compact k x).add (sliceAt_compact l y))
        ((slice_convex ci x).add (slice_convex cj y)) ((slice_ne hx).add (slice_ne hy))
        (close_add (cf x hx fx) (cm y hy my))
      exact good.le.trans ((le_add_of_nonneg_right nfx).trans (le_add_of_nonneg_right nmy))
    exact bad.trans (by linarith only [mul_le_mul_of_nonneg_left (le_of_not_gt my) nn,nfx,pε])
  exact bad.trans (by linarith only [mul_le_mul_of_nonneg_left (le_of_not_gt fx) nn,nmy,pε])

theorem joint_limit (k : IsCompact I) (l : IsCompact J)
    (ci : Convex ℝ I) (cj : Convex ℝ J) (d : Body (base I)) (e : Body (base J))
    (h : Tracks I u A) (g : Tracks J v B) (a : Body (A+B)) (w : X) :
    Tendsto (fun t : ℝ => mean (base I) (base J) (t • u) (t • v) (sectionValue I J w))
      atTop (𝓝 (laplace (A+B) w)) :=
  independent_limit k l ci cj d e h g a w tendsto_id tendsto_id

end Matheron.DoubleTilt
