import Prism

open Set
open scoped Pointwise
noncomputable section
namespace Matheron.Fibre

local notation "Plane" => ℝ × ℝ
local notation "Solid" => Plane × ℝ
local notation "Space" => (Plane × Plane) × ℝ
local notation "E₅" => EuclideanSpace ℝ (Fin 5)
variable {A B : Set Solid} {K L : Set E₅}

/-- The first coordinate of the solid factor is the other horizontal
variable. Its last coordinate absorbs the height of the prism. -/
private def shear (l : Plane →ₗ[ℝ] ℝ) : Space ≃ₗ[ℝ] (Plane × Solid) where
  toFun p := (p.1.1,p.1.2,p.2-l p.1.1)
  invFun q := ((q.1,q.2.1),q.2.2+l q.1)
  left_inv p := by simp
  right_inv q := by simp
  map_add' p q := by simp; abel
  map_smul' t p := by simp [mul_sub]

private def absorb (B : Set Solid) (I : Set ℝ) : Set Solid :=
  {p | p.2 ∈ I + slice B p.1}

private theorem shear_mem {l : Plane →ₗ[ℝ] ℝ} {I : Set ℝ}
    (h : ∀ x z, (x,z) ∈ A ↔ x ∈ Prod.fst '' A ∧ z - l x ∈ I) (B : Set Solid) (p : Space) :
    p ∈ fuse A B ↔ (shear l) p ∈ (Prod.fst '' A) ×ˢ absorb B I := by
  obtain ⟨⟨x,y⟩,z⟩ := p
  change z ∈ slice A x + slice B y ↔ x ∈ Prod.fst '' A ∧ z-l x ∈ I + slice B y
  constructor
  · rintro ⟨u,hu,v,hv,e⟩
    change u+v = z at e
    obtain ⟨hx,hi⟩ := (h x u).mp hu
    exact ⟨hx,u-l x,hi,v,hv,by change u-l x + v = z-l x; rw [← e]; abel⟩
  · rintro ⟨hx,i,hi,v,hv,e⟩
    change i+v = z-l x at e
    exact ⟨i+l x,(h _ _).mpr ⟨hx,by simpa⟩,v,hv,by change i+l x+v = z; linarith⟩

private theorem absorb_neg {c : ℝ} {I : Set ℝ} (h : ∀ i, i ∈ I ↔ c-i ∈ I)
    (p : Solid) : p ∈ absorb (-B) I ↔ p - (0,c) ∈ -absorb B I := by
  obtain ⟨y,z⟩ := p
  change z ∈ I + slice (-B) y ↔ -((y,z)-(0,c)) ∈ absorb B I
  rw [neg_sub]
  change z ∈ I + slice (-B) y ↔ c-z ∈ I + slice B (0-y)
  rw [zero_sub]
  constructor
  · rintro ⟨i,hi,v,hv,e⟩
    change i+v = z at e
    exact ⟨c-i,(h i).mp hi,-v,hv,by change c-i + -v = c-z; linarith⟩
  · rintro ⟨i,hi,v,hv,e⟩
    change i+v = c-z at e
    refine ⟨c-i,(h i).mp hi,-v,?_,?_⟩
    · change -(y,-v) ∈ B
      simpa using (show (-y,v) ∈ B from hv)
    · change c-i + -v = z
      linarith

private theorem shifted_image {X Y : Type} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (e : X ≃ₗ[ℝ] Y) (s : Y) {C : Set X} {D : Set Y}
    (h : ∀ x, x ∈ C ↔ e x - s ∈ D) : (fun x => e x - s) '' C = D := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (h x).mp hx
  · intro hy
    have eq : e (e.symm (y+s)) - s = y := by simp
    exact ⟨_,(h _).mpr (eq.symm ▸ hy),eq⟩

/-- Raw product coordinates, before deriving full dimensionality
and lack of centres from the original pair. -/
def Displays (K L : Set E₅) (X Y : Type) [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] : Prop :=
  ∃ (e : E₅ ≃ₗ[ℝ] (X × Y)) (C : Set X) (D : Set Y) (s t : X × Y),
    (fun x => e x - s) '' K = C ×ˢ D ∧ (fun x => e x - t) '' L = C ×ˢ (-D)

theorem display_left {e : E₅ ≃ₗ[ℝ] Space} {s t : Space} (a : Prism A)
    (k : (fun x => e x - s) '' K = fuse A B)
    (m : (fun x => e x - t) '' L = fuse A (-B)) : Displays K L Plane Solid := by
  obtain ⟨l,I,⟨c,hc⟩,h⟩ := a
  let d := shear l
  let f := e.trans d
  have inj (u : Space) : Function.Injective (fun x => e x - u) :=
    fun _ _ he => e.injective (sub_left_inj.mp he)
  refine ⟨f,Prod.fst '' A,absorb B I,d s,d t + (0,0,c),?_,?_⟩
  · apply shifted_image
    intro x
    have j := (inj s).mem_set_image (a := x) (s := K)
    rw [k,shear_mem h,map_sub] at j
    exact j.symm
  · apply shifted_image
    intro x
    have j := (inj t).mem_set_image (a := x) (s := L)
    rw [m,shear_mem h,map_sub] at j
    rw [← j,sub_add_eq_sub_sub,mem_prod,mem_prod,Prod.fst_sub,Prod.snd_sub]
    change (d (e x) - d t).1 ∈ Prod.fst '' A ∧ (d (e x) - d t).2 ∈ absorb (-B) I ↔ _
    rw [absorb_neg hc]
    simp [f,d]

private def swap : Space ≃ₗ[ℝ] Space :=
  LinearEquiv.prodCongr (LinearEquiv.prodComm ℝ Plane Plane) (LinearEquiv.refl ℝ ℝ)

private theorem swap_image (A B : Set Solid) : swap '' fuse A B = fuse B A := by
  rw [fuse_add,fuse_add,image_add,image_image,image_image,add_comm]
  rfl

theorem flip_product {X Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (F : Set X) (G : Set Y) :
    (LinearEquiv.prodComm ℝ X Y) '' (F ×ˢ G) = G ×ˢ F := by
  ext z
  rw [LinearEquiv.image_eq_preimage_symm,mem_preimage,mem_prod,mem_prod,and_comm]
  rfl

theorem display_right {e : E₅ ≃ₗ[ℝ] Space} {s t : Space} (b : Prism B)
    (k : (fun x => e x - s) '' K = fuse A B)
    (m : (fun x => e x - t) '' L = fuse A (-B)) : Displays K L Solid Plane := by
  have w : (fun x => (e.trans swap) x - swap s) '' K = fuse B A := by
    rw [← swap_image,← k,image_image]
    simp [map_sub]
  have z : (fun x => (e.trans swap) x - -swap t) '' (-L) = fuse B (-A) := by
    have eq : -fuse A (-B) = fuse (-A) B := by
      rw [fuse_add,fuse_add,image_neg,image_neg,neg_add,neg_neg]
    rw [← swap_image,← eq,← m,← image_neg_eq_neg,← image_neg_eq_neg,image_image,image_image,image_image]
    simp [sub_eq_add_neg,add_comm]
  obtain ⟨d,C,D,u,v,p,q⟩ := display_left b w z
  let r := LinearEquiv.prodComm ℝ Plane Solid
  refine ⟨d.trans r,D,C,r u,-r v,?_,?_⟩
  · rw [← flip_product,← p,image_image]
    simp [r]
  · have eq : -(C ×ˢ (-D)) = (-C) ×ˢ D := by
      ext w
      simp
    rw [← flip_product,← eq,← q,← image_neg_eq_neg,← image_neg_eq_neg,image_image,image_image,image_image]
    simp [r,sub_eq_add_neg,add_comm]

end Matheron.Fibre
