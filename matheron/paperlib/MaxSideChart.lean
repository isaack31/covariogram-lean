import MaxSideChoice

/-! Coordinates determined by a maximizing side. The two support
inequalities obtained by turning at the endpoints prove that the entire
upper face, including nonvertices, is exactly the required segment. -/
open Set Module Matheron.Liu Matheron.FourRays
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.DoubleTilt.Turn.MaxSide

local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "P" => ℝ × ℝ
local notation "Form" => X →ₗ[ℝ] ℝ
variable {S V : Set X} {p q : X}


variable {e : X ≃L[ℝ] P}

def ab (e : X ≃L[ℝ] P) : Form := (LinearMap.fst ℝ ℝ ℝ).comp e.toLinearEquiv.toLinearMap
def ht (e : X ≃L[ℝ] P) : Form := (LinearMap.snd ℝ ℝ ℝ).comp e.toLinearEquiv.toLinearMap

structure Cart (S V : Set X) (p q : X) (e : X ≃L[ℝ] P) : Prop where
  choice : Choice S V p q
  ep : e p = (1,1)
  eq : e q = (-1,1)
  zq : ∀ z, 2 * area z q = ((e z).1 + (e z).2) * area p q
  pz : ∀ z, 2 * area p z = ((e z).2 - (e z).1) * area p q

theorem coordinates (ch : Choice S V p q) : ∃ e, Cart S V p q e := by
  let L : X →ₗ[ℝ] P :=
    { toFun := fun z => ((area z q - area p z) / area p q,
                         (area z q + area p z) / area p q)
      map_add' := by intro x y; ext <;> simp [area] <;> ring
      map_smul' := by intro b x; ext <;> simp [area,smul_eq_mul] <;> ring }
  have nz := ch.pos.ne'
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).2
    intro z h
    change ((area z q - area p z) / area p q, (area z q + area p z) / area p q) =
      ((0:ℝ),(0:ℝ)) at h
    obtain ⟨a,b⟩ := Prod.mk.inj h
    have d := (div_eq_zero_iff.mp a).resolve_right nz
    have s := (div_eq_zero_iff.mp b).resolve_right nz
    have zq : area z q = 0 := by linarith
    have pz : area p z = 0 := by linarith
    ext i
    fin_cases i
    · change z 0 = 0
      apply mul_left_cancel₀ nz
      unfold area at zq pz ⊢
      linear_combination p 0 * zq + q 0 * pz
    · change z 1 = 0
      apply mul_left_cancel₀ nz
      unfold area at zq pz ⊢
      linear_combination p 1 * zq + q 1 * pz
  have dim : finrank ℝ X = finrank ℝ P := by simp
  let e := (LinearEquiv.ofBijective L
    ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩).toContinuousLinearEquiv
  have ev (z : X) : e z = ((area z q - area p z) / area p q,
                            (area z q + area p z) / area p q) := rfl
  have same (z : X) : area z z = 0 := by unfold area; ring
  refine ⟨e,ch,?_,?_,?_,?_⟩
  · rw [ev,same]
    simp [nz]
  · rw [ev,same]
    simp [nz]
  · intro z
    rw [ev]
    dsimp only
    rw [← add_div,div_mul_cancel₀ _ nz]
    ring
  intro z
  rw [ev]
  dsimp only
  rw [← sub_div,div_mul_cancel₀ _ nz]
  ring

theorem Cart.level (c : Cart S V p q e) {L : Form} (hp : L p = 1) (hq : L q = 1)
    (z : X) : L z = (e z).2 := by
  let a := ((e z).1 + (e z).2) / 2
  let b := ((e z).2 - (e z).1) / 2
  have dec : a • p + b • q = z := by
    apply e.injective
    rw [map_add,map_smul,map_smul,c.ep,c.eq]
    ext <;> simp [a,b,smul_eq_mul] <;> ring
  calc
    L z = L (a • p + b • q) := congrArg L dec.symm
    _ = (e z).2 := by
      rw [map_add,map_smul,map_smul,hp,hq,smul_eq_mul,smul_eq_mul]
      unfold a b
      ring

theorem Cart.support (c : Cart S V p q e) :
    ∀ z ∈ S, (e z).2 ≤ 1 := by
  obtain ⟨L,hp,hq,cap⟩ := c.choice.edge
  intro z hz
  rw [← c.level hp hq]
  exact cap z hz

theorem Cart.strip (c : Cart S V p q e) (sym : -S = S) :
    ∀ z ∈ S, |(e z).2| ≤ 1 := by
  intro z hz
  have low := c.support _ (opposite sym hz)
  rw [map_neg,Prod.snd_neg] at low
  exact abs_le.mpr ⟨by linarith,c.support z hz⟩

theorem Cart.endpoints (c : Cart S V p q e) :
    ∀ z ∈ V, (e z).2 = 1 → |(e z).1| ≤ 1 := by
  obtain ⟨L,hp,hq,cap⟩ := c.choice.edge
  intro z hz h
  have lz : L z = 1 := (c.level hp hq z).trans h
  have lo := c.choice.best p c.choice.left z hz ⟨L,hp,lz,cap⟩
  have hi := c.choice.best z hz q c.choice.right ⟨L,lz,hq,cap⟩
  have dl := c.pz z
  have dh := c.zq z
  rw [h] at dl dh
  apply abs_le.mpr
  constructor
  · apply (mul_le_mul_iff_left₀ c.choice.pos).mp
    linarith
  apply (mul_le_mul_iff_left₀ c.choice.pos).mp
  linarith

theorem tilted (fin : V.Finite) (hull : S = convexHull ℝ V) (sym : -S = S)
    (x y : Form) (hp : p ∈ V) (xp : x p = 1) (yp : y p = 1)
    (high : ∀ z ∈ S, y z ≤ 1) (endpt : ∀ z ∈ V, y z = 1 → x z ≤ 1) :
    ∃ r ∈ V, y r < 1 ∧ ∃ m : ℝ, x r + m * y r = 1 + m ∧
      ∀ z ∈ S, x z + m * y z ≤ 1 + m := by
  have pin : p ∈ S := by rw [hull]; exact subset_convexHull ℝ _ hp
  have sub : V ⊆ S := hull.symm ▸ subset_convexHull ℝ V
  have top (z : X) (hz : z ∈ V) : y z ≤ y p := (high z (sub hz)).trans_eq yp.symm
  have right (z : X) (hz : z ∈ V) (h : y z = y p) : x z ≤ x p :=
    (endpt z hz (h.trans yp)).trans_eq xp.symm
  obtain ⟨r,hr,lt,m,eq,cap⟩ := pivot fin x y top right
    (lower_contact hull sym y pin (by rw [yp]; norm_num))
  rw [yp] at lt
  simp only [xp,yp,mul_one] at eq cap
  exact ⟨r,hr,lt,m,eq,upper hull (x + m • y) cap⟩

theorem horizontal {D : Set P} (d : Convex ℝ D) {r y : ℝ} (pos : 0 < r)
    (a : (-r,y) ∈ D) (b : (r,y) ∈ D) {x : ℝ} (hx : |x| ≤ r) : (x,y) ∈ D := by
  let t := (x+r) / (2*r)
  have ht : 0 ≤ t := div_nonneg (by linarith [(abs_le.mp hx).1]) (by positivity)
  have le : t ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2*r)).mpr
    (by linarith [(abs_le.mp hx).2])
  have h := d a b (sub_nonneg.mpr le) ht (sub_add_cancel 1 t)
  have id : (1-t) • (-r,y) + t • (r,y) = (x,y) := by
    ext <;> simp [smul_eq_mul]
    · have eq : t * (2*r) = x+r := div_mul_cancel₀ _ (by positivity)
      linarith
    ring
  rwa [id] at h

theorem Cart.tilt (c : Cart S V p q e) (fin : V.Finite)
    (hull : S = convexHull ℝ V) (sym : -S = S) :
    ∃ r ∈ V, (e r).2 < 1 ∧ ∃ m : ℝ, (e r).1 + m * (e r).2 = 1 + m ∧
      ∀ z ∈ S, (e z).1 + m * (e z).2 ≤ 1 + m :=
  tilted fin hull sym (ab e) (ht e) c.choice.left
    (show (e p).1 = 1 by rw [c.ep]) (show (e p).2 = 1 by rw [c.ep])
    c.support (fun z hz h => (abs_le.mp (c.endpoints z hz h)).2)

theorem Cart.frame (c : Cart S V p q e) (body : Body S) (fin : V.Finite)
    (hull : S = convexHull ℝ V) (sym : -S = S) : ∃ u v, SideFrame S e u v := by
  let u := (InnerProductSpace.toDual ℝ X).symm (ab e).toContinuousLinearMap
  let v := (InnerProductSpace.toDual ℝ X).symm (ht e).toContinuousLinearMap
  have first (z : X) : (e z).1 = ⟪u,z⟫ := by
    symm
    exact InnerProductSpace.toDual_symm_apply
  have second (z : X) : (e z).2 = ⟪v,z⟫ := by
    symm
    exact InnerProductSpace.toDual_symm_apply
  have sub : V ⊆ S := hull.symm ▸ subset_convexHull ℝ V
  have left := sub c.choice.left
  have right := sub c.choice.right
  refine ⟨u,v,first,second,?_,?_,?_⟩
  · obtain ⟨z,hz,val,high⟩ := body.max_support 0 v
    have lo := high _ left
    simp only [sub_zero,← second,c.ep] at val lo
    exact val.trans (le_antisymm (c.support z hz) lo)
  · rintro _ ⟨z,hz,rfl⟩
    exact c.strip sym z hz
  intro x
  constructor
  · rintro ⟨z,hz,h⟩
    obtain ⟨_,_,_,m,_,cap⟩ := c.tilt fin hull sym
    have hi := cap z hz
    rw [h] at hi
    have n : (-ab e) q = 1 := by change -(e q).1 = 1; rw [c.eq]; norm_num
    have endpt (z : X) (hz : z ∈ V) (h : ht e z = 1) : (-ab e) z ≤ 1 :=
      neg_le.mpr (abs_le.mp (c.endpoints z hz h)).1
    obtain ⟨_,_,_,k,_,lower⟩ := tilted fin hull sym (-ab e) (ht e) c.choice.right n
      (show (e q).2 = 1 by rw [c.eq]) c.support endpt
    have lo := lower z hz
    change -(e z).1 + k * (e z).2 ≤ 1+k at lo
    rw [h] at lo
    dsimp only at lo hi
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  intro hx
  exact horizontal (body.convex.linear_image e.toLinearEquiv.toLinearMap) zero_lt_one
    ⟨q,right,c.eq⟩ ⟨p,left,c.ep⟩ hx

end Matheron.DoubleTilt.Turn.MaxSide
