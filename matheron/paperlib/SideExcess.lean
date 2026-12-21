import PhysicalRectangles

/-! Compare both excesses before taking any limit. A small homothety
moves each outward part into the middle strip of one of the two
thickenings. The contraction is uniform over bounded sections. -/

open Set MeasureTheory
open scoped Pointwise
noncomputable section
namespace Matheron.DoubleTilt.Rectangles
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Frame" => (X ≃L[ℝ] (ℝ × ℝ))
variable {e : Frame} {T A B C U : Set X} {a b d h p q t : ℝ}

def middle (e : Frame) (b : ℝ) (T U A : Set X) :=
  {z ∈ (U+A) \ (T+A) | |(e z).2| ≤ b/2}

private def cap (e : Frame) (w σ : ℝ) (S : Set X) :=
  {z ∈ S | w < σ * (e z).1}

private theorem coords (s : InFrame e T a b) {z : X} :
    z ∈ T ↔ (e z).1 ∈ Icc (-a) a ∧ (e z).2 ∈ Icc (-b) b := by
  have h : z ∈ T ↔ e z ∈ e '' T := by
    constructor
    · exact fun hz => ⟨z,hz,rfl⟩
    rintro ⟨w,hw,eq⟩
    exact e.injective eq ▸ hw
  rw [s.image] at h
  exact h

private theorem contract (s : InFrame e T a b) (x : InFrame e A p 0) (c : InFrame e C d h)
    (conv : Convex ℝ U) (sub : T ⊆ U) (dp : d ≤ p) (pos : 0 < t) (small : t ≤ 1/2)
    (hh : t*h ≤ b/2) (bd : ∀ z ∈ U+C, t * |(e z).2| ≤ b/2)
    {σ : ℝ} (sign : σ = 1 ∨ σ = -1) :
    ∃ v : X, v +ᵥ (t • cap e (a+d) σ (U+C)) ⊆ middle e b T U A := by
  let v := e.symm (σ*((1-t)*a+p-t*d),0)
  have ev : e v = (σ*((1-t)*a+p-t*d),0) := e.apply_symm_apply _
  refine ⟨v,?_⟩
  rintro _ ⟨_,⟨z,⟨hz,out⟩,rfl⟩,rfl⟩
  change v + t • z ∈ middle e b T U A
  have ew : e (v + t • z) = (σ*((1-t)*a+p-t*d)+t*(e z).1,t*(e z).2) := by
    rw [map_add,ev,map_smul]
    exact Prod.ext rfl (zero_add _)
  have away : a+p < σ * (e (v + t • z)).1 := by
    rw [ew]
    rcases sign with rfl|rfl <;> nlinarith [mul_lt_mul_of_pos_left out pos]
  refine ⟨⟨?_,?_⟩,?_⟩
  · obtain ⟨u,hu,r,hr,rfl⟩ := hz
    obtain ⟨⟨l₁,u₁⟩,⟨l₂,u₂⟩⟩ := (coords c).mp hr
    let y := e.symm (σ*a,t*(e r).2/(1-t))
    let w := e.symm (σ*(p-t*d)+t*(e r).1,0)
    have one : 0 < 1-t := by linarith
    have ey : e y = (σ*a,t*(e r).2/(1-t)) := e.apply_symm_apply _
    have ew' : e w = (σ*(p-t*d)+t*(e r).1,0) := e.apply_symm_apply _
    have hy : y ∈ T := by
      rw [coords s,ey]
      refine ⟨?_,?_⟩
      · rcases sign with rfl|rfl <;> simp only [mem_Icc] <;> constructor <;> linarith [s.width]
      simp only [mem_Icc,le_div_iff₀ one,div_le_iff₀ one]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left l₂ pos.le,
        mul_le_mul_of_nonneg_left u₂ pos.le,s.height]
    have hw : w ∈ A := by
      rw [coords x,ew']
      refine ⟨?_,by simp⟩
      have td : t*d ≤ p := (mul_le_of_le_one_left c.width (by linarith : t ≤ 1)).trans dp
      rcases sign with rfl|rfl <;> simp only [mem_Icc] <;> constructor <;>
        nlinarith [mul_le_mul_of_nonneg_left l₁ pos.le,mul_le_mul_of_nonneg_left u₁ pos.le]
    refine ⟨_,conv hu (sub hy) pos.le one.le (add_sub_cancel _ _),w,hw,?_⟩
    apply e.injective
    simp only [map_add,map_smul,ey,ew',ev]
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    · ring
    field_simp
    ring
  · intro inside
    obtain ⟨⟨l,r⟩,_⟩ := (coords (s.add x)).mp inside
    rcases sign with rfl|rfl <;> linarith
  rw [ew]
  change |t * (e z).2| ≤ b/2
  rw [abs_mul,abs_of_pos pos]
  exact bd z hz

private theorem frame_compact (x : InFrame e A p q) : IsCompact A := by
  have h : IsCompact (e '' A) := by
    rw [x.image]
    exact isCompact_Icc.prod isCompact_Icc
  simpa only [e.symm_image_image] using h.image e.symm.continuous

private def sides (e : Frame) (w : ℝ) (S : Set X) := cap e w 1 S ∪ cap e w (-1) S

private theorem two_caps (s : InFrame e T a b) (x : InFrame e A p 0) (c : InFrame e C d h)
    (conv : Convex ℝ U) (ku : IsCompact U) (sub : T ⊆ U) (dp : d ≤ p)
    (pos : 0 < t) (small : t ≤ 1/2) (hh : t*h ≤ b/2)
    (bd : ∀ z ∈ U+C, t * |(e z).2| ≤ b/2) :
    t^2 * volume.real (sides e (a+d) (U+C)) ≤ 2 * volume.real (middle e b T U A) := by
  have one (σ : ℝ) (hs : σ = 1 ∨ σ = -1) :
      t^2 * volume.real (cap e (a+d) σ (U+C)) ≤ volume.real (middle e b T U A) := by
    obtain ⟨v,hv⟩ := contract s x c conv sub dp pos small hh bd hs
    have fin : volume (middle e b T U A) ≠ ⊤ :=
      measure_ne_top_of_subset (show middle e b T U A ⊆ U+A from fun _ hz => hz.1.1)
        (ku.add (frame_compact x)).measure_lt_top.ne
    have le := measureReal_mono (μ := volume) hv fin
    rw [measureReal_def,measure_vadd,Measure.addHaar_smul_of_nonneg volume pos.le,
      finrank_euclideanSpace_fin,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg t)] at le
    exact le
  unfold sides
  refine (mul_le_mul_of_nonneg_left (measureReal_union_le _ _) (sq_nonneg t)).trans ?_
  rw [mul_add,two_mul]
  exact add_le_add (one _ (.inl rfl)) (one _ (.inr rfl))

local notation "flipE" => ContinuousLinearEquiv.prodComm ℝ ℝ ℝ

/-- Both choices of the added segment obey the same bound, using the
same two middle strips. All areas are in the original Euclidean plane. -/
theorem paired_excess (s : InFrame e T a b) (x : InFrame e A p 0) (y : InFrame e B 0 q)
    (c : InFrame e C d h) (conv : Convex ℝ U) (ku : IsCompact U) (sub : T ⊆ U)
    (dp : d ≤ p) (hq : h ≤ q) (pos : 0 < t) (small : t ≤ 1/2)
    (dx : t*d ≤ a/2) (dy : t*h ≤ b/2)
    (bd : ∀ z ∈ U+C, t * |(e z).1| ≤ a/2 ∧ t * |(e z).2| ≤ b/2) :
    t^2 * volume.real ((U+C) \ (T+C)) ≤
      2 * (volume.real (middle e b T U A) + volume.real (middle (e.trans flipE) a T U B)) := by
  let f := e.trans flipE
  have cover : (U+C) \ (T+C) ⊆ sides e (a+d) (U+C) ∪ sides f (b+h) (U+C) := by
    rintro z ⟨hz,out⟩
    by_cases xl : -(a+d) ≤ (e z).1
    · by_cases xr : (e z).1 ≤ a+d
      · by_cases yl : -(b+h) ≤ (e z).2
        · exact .inr (.inl ⟨hz,by
            change b+h < 1*(e z).2
            rw [one_mul]
            exact lt_of_not_ge (fun yr => out ((coords (s.add c)).mpr ⟨⟨xl,xr⟩,yl,yr⟩))⟩)
        exact .inr (.inr ⟨hz,by change b+h < -1*(e z).2; linarith⟩)
      exact .inl (.inl ⟨hz,by linarith⟩)
    exact .inl (.inr ⟨hz,by linarith⟩)
  have incl : sides e (a+d) (U+C) ∪ sides f (b+h) (U+C) ⊆ U+C := by
    rintro z ((h|h)|(h|h)) <;> exact h.1
  have fin := measure_ne_top_of_subset incl
    ((ku.add (frame_compact c)).measure_lt_top (μ := volume)).ne
  have le := (measureReal_mono cover fin).trans (measureReal_union_le _ _)
  refine (mul_le_mul_of_nonneg_left le (sq_nonneg t)).trans ?_
  rw [mul_add,mul_add]
  exact add_le_add
    (two_caps s x c conv ku sub dp pos small dy (fun z hz => (bd z hz).2))
    (two_caps s.swap y.swap c.swap conv ku sub hq pos small dx (fun z hz => (bd z hz).1))

/-- A single positive constant works for every section in the bounding
box. The two middle strips are measured on the very same translate. -/
theorem coupled_excess (s : InFrame e T a b) (x : InFrame e A p 0) (y : InFrame e B 0 q)
    (pa : 0 < a) (pb : 0 < b) (M : ℝ) (nn : 0 ≤ M) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ U : Set X, Convex ℝ U → IsCompact U → T ⊆ U →
      (∀ u ∈ U, |(e u).1| ≤ M ∧ |(e u).2| ≤ M) →
      κ * (volume.real ((U+A) \ (T+A)) + volume.real ((U+B) \ (T+B))) ≤
        volume.real (middle e b T U A) + volume.real (middle (e.trans flipE) a T U B) := by
  let R := M+p+q+1
  have hp := x.width
  have hq := y.height
  have pr : 0 < R := by unfold R; positivity
  let t := min (1/2) (min (a/2/R) (b/2/R))
  have pos : 0 < t := by unfold t; positivity
  have small : t ≤ 1/2 := min_le_left _ _
  have both : t ≤ min (a/2/R) (b/2/R) := min_le_right _ _
  have wa := (le_div_iff₀ pr).mp (le_min_iff.mp both).1
  have wb := (le_div_iff₀ pr).mp (le_min_iff.mp both).2
  refine ⟨t^2/4,by positivity,?_⟩
  intro U conv ku sub bd
  have est {C : Set X} {d h : ℝ} (c : InFrame e C d h) (dc : d ≤ p) (hc : h ≤ q) :
      t^2 * volume.real ((U+C) \ (T+C)) ≤
        2 * (volume.real (middle e b T U A) + volume.real (middle (e.trans flipE) a T U B)) := by
    have left {r : ℝ} (l : r ≤ R) := (mul_le_mul_of_nonneg_left l pos.le).trans wa
    have right {r : ℝ} (l : r ≤ R) := (mul_le_mul_of_nonneg_left l pos.le).trans wb
    refine paired_excess s x y c conv ku sub dc hc pos small
      (left (by unfold R; linarith)) (right (by unfold R; linarith)) ?_
    rintro z ⟨u,hu,v,hv,rfl⟩
    obtain ⟨l,r⟩ := bd u hu
    obtain ⟨f,g⟩ := (coords c).mp hv
    rw [map_add,Prod.fst_add,Prod.snd_add]
    refine ⟨left ((abs_add_le _ _).trans ?_),right ((abs_add_le _ _).trans ?_)⟩
    · unfold R
      linarith [abs_le.mpr f]
    unfold R
    linarith [abs_le.mpr g]
  linarith only [est x le_rfl hq,est y hp le_rfl]

def gapArea (T A : Set X) (U : Set X) := volume.real ((U+A) \ (T+A))

def middleArea (e : Frame) (b : ℝ) (T A : Set X) (U : Set X) :=
  volume.real (middle e b T U A)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The probability normalization is separate in the two directions.
The section map and the unnormalized weights must be shared. -/
def MiddleBound (e : Frame) (a b : ℝ) (T A B : Set X) (M κ : ℝ)
    (V : Ω → Set X) (μ : Measure Ω) : Prop :=
  (∀ᵐ i ∂μ, Convex ℝ (V i) ∧ IsCompact (V i) ∧ T ⊆ V i ∧
    ∀ u ∈ V i, |(e u).1| ≤ M ∧ |(e u).2| ≤ M) →
  Integrable (gapArea T A ∘ V) μ → Integrable (gapArea T B ∘ V) μ →
  Integrable (middleArea e b T A ∘ V) μ → Integrable (middleArea (e.trans flipE) a T B ∘ V) μ →
  0 < (∫ i, gapArea T A (V i) ∂μ) → 0 < (∫ i, gapArea T B (V i) ∂μ) →
  κ ≤ (∫ i, middleArea e b T A (V i) ∂μ) / (∫ i, gapArea T A (V i) ∂μ) ∨
  κ ≤ (∫ i, middleArea (e.trans flipE) a T B (V i) ∂μ) / (∫ i, gapArea T B (V i) ∂μ)

theorem mean_middle (s : InFrame e T a b) (x : InFrame e A p 0) (y : InFrame e B 0 q)
    (pa : 0 < a) (pb : 0 < b) (M : ℝ) (nn : 0 ≤ M) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (V : Ω → Set X) (μ : Measure Ω), MiddleBound e a b T A B M κ V μ := by
  obtain ⟨κ,hκ,all⟩ := coupled_excess s x y pa pb M nn
  refine ⟨κ,hκ,?_⟩
  intro V μ h iA iB iX iY pA pB
  have cmp := integral_mono_ae ((iA.add iB).const_mul κ) (iX.add iY) (by
    filter_upwards [h] with i hi
    exact all (V i) hi.1 hi.2.1 hi.2.2.1 hi.2.2.2)
  simp only [Pi.add_apply] at cmp
  rw [integral_const_mul,integral_add iA iB,integral_add iX iY] at cmp
  rw [le_div_iff₀ pA,le_div_iff₀ pB]
  apply or_iff_not_imp_left.mpr
  intro fail
  rw [mul_add] at cmp
  exact le_of_not_gt (fun other => (not_lt_of_ge cmp) (add_lt_add (lt_of_not_ge fail) other))

/-- This uses the fixed section and the two actual, attained segments in
the common frame. The lower bound is uniform in the averaging measure. -/
theorem LastBox.middle_bound {I J : Set (X × X)} {F : Family I} {G : Family J}
    (last : LastBox e F G) (i : F.idx) :
    ∃ (j k : G.idx) (a b p q : ℝ), 0 < a ∧ 0 < b ∧ 0 < p ∧ 0 < q ∧
      InFrame e (F.sets i) a b ∧ InFrame e (G.sets j) p 0 ∧ InFrame e (G.sets k) 0 q ∧
      ∀ M : ℝ, 0 ≤ M → ∃ κ : ℝ, 0 < κ ∧ ∀ (V : Ω → Set X) (μ : Measure Ω),
        MiddleBound e a b (F.sets i) (G.sets j) (G.sets k) M κ V μ := by
  obtain ⟨_,rows,full,p,q,pp,pq,⟨j,x⟩,⟨k,y⟩,_⟩ := last
  obtain ⟨a,b,s⟩ := rows i
  obtain ⟨pa,pb⟩ := s.pos ⟨(F.shape i).convex,(F.shape i).isCompact,full i⟩
  exact ⟨j,k,a,b,p,q,pa,pb,pp,pq,s,x,y,mean_middle s x y pa pb⟩

end Matheron.DoubleTilt.Rectangles
