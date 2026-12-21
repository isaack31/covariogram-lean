import OrientedLines
import GenericSections
import ContactRigidity

/-! From exposed sections to one matrix. The indices retain the
orientation of each contact. The polynomials see only the slopes. -/

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology Pointwise
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)

open Matheron.Boundary Matheron.Liu
local notation "Coords" => ((X × X) × X)
variable {I J : Set (X × X)} {u v : X}
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "Z" => (E₆ →L[ℝ] ℂ)
variable {K L : Set E₆} {p q : E₆} {φ : E₆ ≃L[ℝ] Coords} {f g : Z → ℂ}
open Matheron.Contact Matheron.Mean Matheron.FourRays
local notation "Map₂" => (X →L[ℝ] E₆)
variable {d e : ℕ} {U : Map₂}

abbrev Sign := {b : ℝ // |b| = 1}

theorem Sign.ne (r : Sign) : (r:ℝ) ≠ 0 :=
  abs_ne_zero.mp (by rw [r.property]; exact one_ne_zero)

abbrev Rays (R : Set ℝ) := ↥R × Sign

def normal {R : Set ℝ} (s : Rays R) : X := (s.2:ℝ) • ray s.1

variable {ι κ : Type*} {x : ι → ℝ} {y : κ → ℝ} {A : ι → Set X} {B : κ → Set X}

private theorem undo_shifts {P Q : Set X} (h : Body (P+Q)) (w a b : X) :
    Real.exp (-⟪w,a⟫) * Real.exp (-⟪w,b⟫) * laplace (P + {a} + (Q + {b})) w =
      laplace (P + Q) w := by
  rw [show P + {a} + (Q + {b}) = P + Q + {a} + {b} by ac_rfl,
    SignedCaps.laplace_add (SignedCaps.shifted h a),SignedCaps.laplace_add h,
    Real.exp_neg,Real.exp_neg]
  field_simp

private theorem product_limit (k : IsCompact I) (l : IsCompact J)
    (ci : Convex ℝ I) (cj : Convex ℝ J) (di : Body (base I)) (dj : Body (base J))
    {P Q : Set X} {α β : X} (la : Tracks I u (P + {α})) (lb : Tracks J v (Q + {β}))
    (h : Body (P+Q)) (w : X) {c : ℝ} (pc : 0 < c) {F : Z → ℂ}
    (eq : ∀ a b w : X, val F (first φ a + second φ b + vertical φ w) =
        c * laplace (base I) a * laplace (base J) b * mean (base I) (base J) a b
          (sectionValue I J w)) (d e : ℕ) :
    Tendsto (fun n : ℕ =>
      normalizer (base I) u (Real.exp (-⟪w,α⟫)/c) d e n *
      normalizer (base J) v (Real.exp (-⟪w,β⟫)) e d n *
      val F ((n:ℝ) • first φ u + (n:ℝ) • second φ v + vertical φ w))
      atTop (𝓝 (laplace (P+Q) w)) := by
  have shifted : Body (P + {α} + (Q + {β})) := by
    rw [show P + {α} + (Q + {β}) = P + Q + {α} + {β} by ac_rfl]
    exact SignedCaps.shifted (SignedCaps.shifted h _) _
  have lim := ((joint_limit k l ci cj di dj la lb shifted w).comp
    tendsto_natCast_atTop_atTop).const_mul (Real.exp (-⟪w,α⟫) * Real.exp (-⟪w,β⟫))
  rw [undo_shifts h] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n pn
  have pn' : 0 < (n:ℝ) := by exact_mod_cast pn
  have pi := di.laplace_pos ((n:ℝ) • u)
  have pj := dj.laplace_pos ((n:ℝ) • v)
  dsimp only [Function.comp_apply,normalizer]
  rw [← map_smul,← map_smul,eq]
  field_simp

def SlopeProduct (x : ι → ℝ) (y : κ → ℝ) (A : ι → Set X) (B : κ → Set X) (d e : ℕ) :=
  ∀ w : X, ∃ (P : ι → Polynomial ℝ) (Q : κ → Polynomial ℝ),
    (∀ i, (P i).natDegree ≤ d) ∧ (∀ j, (Q j).natDegree ≤ e) ∧
    ∀ i j, laplace (A i + B j) w = (P i).eval (y j) * (Q j).eval (x i)

/-- All vertical tilts are allowed. The individual factors are not
assumed to converge or even to satisfy any separate growth estimate. -/
theorem matrix_of_sections (hK : Body K) (hL : Body L) (fac : Factorization K L f g)
    (k : IsCompact I) (l : IsCompact J) (ci : Convex ℝ I) (cj : Convex ℝ J)
    (di : Body (base I)) (dj : Body (base J)) (chart : Chart K I J φ (p+q))
    (ef : ∀ z ∈ pencil (second φ), Along (recentered f p) z d)
    (eg : ∀ z ∈ pencil (first φ), Along (recentered g q) z e)
    {a : ι → Sign} {b : κ → Sign}
    (row : ∀ i, lineJet (recentered g q) e (axis (first φ ((a i:ℝ) • ray (x i)))) 0 ≠ 0)
    (col : ∀ j, lineJet (recentered f p) d (axis (second φ ((b j:ℝ) • ray (y j)))) 0 ≠ 0)
    {α : ι → X} {β : κ → X}
    (la : ∀ i, Tracks I ((a i:ℝ) • ray (x i)) (A i + {α i}))
    (lb : ∀ j, Tracks J ((b j:ℝ) • ray (y j)) (B j + {β j}))
    (body : ∀ i j, Body (A i + B j)) : SlopeProduct x y A B d e := by
  obtain ⟨sf,sg⟩ := fac.shift_bounds hK hL
  have pf := sf.recenter p
  have pg := sg.recenter q
  obtain ⟨c,pc,eq⟩ := coordinates hK k l di dj chart
  obtain ⟨⟨_,left⟩,⟨_,right⟩⟩ := axes_bounds hK k l di dj chart fac pf
  let F := Ultrafilter.of (atTop : Filter ℕ)
  have top : (F : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  intro w
  choose P dp lp using fun i => row_limit pf pg ef (eg _ (signed_mem _ _ _)) (row i)
    di left (vertical φ w) (div_pos (Real.exp_pos (-⟪w,α i⟫)) pc) F top
  choose Q dq lq using fun j => row_limit pg pf eg (ef _ (signed_mem _ _ _)) (col j)
    dj right (vertical φ w) (Real.exp_pos (-⟪w,β j⟫)) F top
  refine ⟨P,Q,dp,dq,fun i j => ?_⟩
  apply tendsto_nhds_unique ((product_limit k l ci cj di dj (la i) (lb j)
    (body i j) w pc eq d e).mono_left top)
  refine ((lp i (y j) _ (b j).property).mul (lq j (x i) _ (a i).property)).congr'
    (Eventually.of_forall fun n => ?_)
  dsimp only [entry]
  rw [add_comm ((n:ℝ) • second φ _),← val_product fac pf]
  ring

/-- Every retained slope indexes two distinct choices of orientation.
Both are available on the very same set of slopes. -/
def Exposes (I : Set (X × X)) (R : Set ℝ) (z : Rays R → X) :=
  ∀ s, z s ∈ base I ∧ supportsAt (base I) (z s) (normal s) ∧
    ∀ x ∈ base I, supportsAt (base I) x (normal s) → x = z s

private theorem select_rows (hK : Body K) (div : TransformDivisor K f)
    (an : AnalyticOnNhd ℂ f univ) (uni : UniformExpansion f (pencil U))
    (k : IsCompact I) (ci : Convex ℝ I) (di : Body (base I)) :
    ∃ (d : ℕ) (R : Set ℝ) (z : Rays R → X), R ∈ residual ℝ ∧ Exposes I R z ∧
      (∀ i ∈ pencil U, Along f i d) ∧
      (∀ s : Rays R, lineJet f d (axis (U (normal s))) 0 ≠ 0) ∧
      ∀ s : Rays R, Tracks I (normal s) (sliceAt I (z s)) := by
  obtain ⟨d,h,fin⟩ := generic_degree hK div an uni
  have off := residual_of_dense_open fin.isClosed.isOpen_compl
    (fin.countable.dense_compl (𝕜 := ℝ))
  obtain ⟨R,hr,pred⟩ := eventually_iff_exists_mem.mp
    (Filter.Eventually.and (show ∀ᶠ s in residual ℝ, lineJet f d (axis (U (ray s))) 0 ≠ 0
      from off) (generic_tracks k ci di))
  choose z hz sup uniq tr using fun s : Rays R => (pred s.1 s.1.property).2 s.2 s.2.ne
  refine ⟨d,R,z,hr,fun s => ⟨hz s,sup s,fun y hy sy => uniq s y hy ?_⟩,
    h,fun s => ?_,tr⟩
  · obtain ⟨w,hw,eq,_⟩ := di.max_support 0 (normal s)
    rw [sub_zero] at eq
    have le := di.le_support 0 (normal s) hy
    rw [sub_zero] at le
    exact le_antisymm le (eq.trans_le (sy w hw))
  · rw [normal,map_smul U,← axis_scale,lineJet_smul an]
    exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr s.2.ne))
      (pred s.1 s.1.property).1

def MatrixContacts (I J : Set (X × X)) :=
    ∃ (d e : ℕ) (R S : Set ℝ) (z : Rays R → X) (w : Rays S → X),
      R ∈ residual ℝ ∧ S ∈ residual ℝ ∧ Exposes I R z ∧ Exposes J S w ∧
      ∀ {ι κ : Type} (x : ι → Rays R) (y : κ → Rays S) (A : ι → Set X) (B : κ → Set X)
        (α : ι → X) (β : κ → X),
        (∀ i, sliceAt I (z (x i)) = A i + {α i}) →
        (∀ j, sliceAt J (w (y j)) = B j + {β j}) →
        (∀ i j, Body (A i + B j)) →
        SlopeProduct (fun i => ((x i).1 : ℝ)) (fun j => ((y j).1 : ℝ)) A B d e

/-- The good sets and base points are fixed before the choice of
subfamilies and before any hypothesis on the number of shapes. -/
theorem residual_matrix (hK : Body K) (hL : Body L) (fac : Factorization K L f g)
    (k : IsCompact I) (l : IsCompact J) (ci : Convex ℝ I) (cj : Convex ℝ J)
    (di : Body (base I)) (dj : Body (base J)) (chart : Chart K I J φ (p+q))
    (uf : UniformExpansion (recentered f p) (pencil (second φ)))
    (ug : UniformExpansion (recentered g q) (pencil (first φ))) :
    MatrixContacts I J := by
  have df : TransformDivisor K f := ⟨g,fac.analyticB,fac.left⟩
  have dg : TransformDivisor K g := ⟨f,fac.analyticA,fun t => (fac.left t).trans (mul_comm _ _)⟩
  obtain ⟨e,R,z,hr,ex,eg,nr,ri⟩ := select_rows hK (dg.recenter q)
    (analytic_recentered fac.analyticB q) ug k ci di
  obtain ⟨d,S,w,hs,ey,ef,ns,sj⟩ := select_rows hK (df.recenter p)
    (analytic_recentered fac.analyticA p) uf l cj dj
  refine ⟨d,e,R,S,z,w,hr,hs,ex,ey,fun {_ _} x y A B α β ha hb body =>
    matrix_of_sections hK hL fac k l ci cj di dj chart ef eg
      (a := fun i => (x i).2) (b := fun j => (y j).2) (fun i => nr (x i)) (fun j => ns (y j))
      (α := α) (β := β) ?_ ?_ body⟩
  · intro i
    rw [← ha]
    exact ri _
  · intro j
    rw [← hb]
    exact sj _

end Matheron.DoubleTilt
