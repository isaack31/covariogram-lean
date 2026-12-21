import HexVertices

/-! No boundary zero in the disks centred at even levels. Along
the sector, the support is one and integer hits must have even phase. -/
open Set Metric MeasureTheory Matheron.Liu Matheron.FourRays
open scoped Pointwise RealInnerProductSpace Real
noncomputable section
namespace Matheron.DoubleTilt.Turn

local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "V" => (X →L[ℝ] ℂ)
variable {S : Set X} {e : X ≃L[ℝ] (ℝ × ℝ)} {u v : X}

theorem layer_diff (u v : X) (j : ℕ) {F : V → ℂ} (an : AnalyticOnNhd ℂ F univ) :
    Differentiable ℂ (Function.uncurry (layer u v F j)) := by
  have d : Differentiable ℂ F := fun w => (an w (mem_univ _)).differentiableAt
  exact d.comp (show Differentiable ℂ (fun p : ℂ × ℂ =>
    sectorAxis u v p.1 (2*j*π+p.2)) by unfold sectorAxis coord; fun_prop)

def dir (u v : X) (b : ℝ) : X := ((1+b)/4) • u + ((3-b)/4) • v

theorem layer_eq (F : V → ℂ) (u v : X) (j : ℕ) (b : ℝ) (z : ℂ) :
    layer u v F j b z = radialValue F (dir u v b) ((2*j*π+z)/π) := by
  unfold layer radialValue
  congr 1
  ext1 x
  have ax (q : X) : axis q x = (⟪q,x⟫:ℂ) := rfl
  simp only [sectorAxis,coord,fourierAxis,add_apply,smul_apply,smul_eq_mul,ax,dir,
    inner_add_left,real_inner_smul_left]
  push_cast
  ring

theorem SideFrame.sector_one (f : SideFrame S e u v) (body : Body S)
    (shape : e '' S = hex) (b : ℝ) (hb : b ∈ Icc (-1:ℝ) 1) :
    supportValue S 0 (dir u v b) = 1 := by
  obtain ⟨z,hz,val,high⟩ := body.max_support 0 (dir u v b)
  have bd : e z ∈ hex := shape ▸ mem_image_of_mem e hz
  have t := (hex_vertices shape).1.1
  have lo := high _ t
  simp only [sub_zero,dir,inner_add_left,real_inner_smul_left,← f.first,← f.second,
    e.apply_symm_apply] at val lo
  apply val.trans
  refine le_antisymm ?_ (by linarith)
  have h : (e z).1 + (e z).2 ≤ 2 :=
    (add_le_add (le_abs_self _) (le_abs_self _)).trans bd.2
  have k := (le_abs_self _).trans bd.1
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 1+b by linarith [hb.1]),
    mul_le_mul_of_nonneg_left k (show 0 ≤ 2-2*b by linarith [hb.2])]

private theorem boundary_level {j : ℕ} (pj : 0 < j) {z : ℂ} (hz : z ∈ sphere (0:ℂ) π)
    (real : (((2*j*π+z)/π : ℂ).re:ℂ) = (2*j*π+z)/π) :
    ∃ n : ℕ, Odd n ∧ (2*j*π+z)/π = (n:ℂ) := by
  have np : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have iz : z.im = 0 := by
    have q := congrArg Complex.im real
    simp [Complex.div_im,Complex.mul_im,Complex.normSq_ofReal] at q
    field_simp [Real.pi_ne_zero] at q
    linarith
  have rz : (z.re:ℂ) = z := by apply Complex.ext <;> simp [iz]
  have e := mem_sphere_zero_iff_norm.mp hz
  rw [← rz,Complex.norm_real,Real.norm_eq_abs] at e
  rw [← rz]
  rcases (abs_eq Real.pi_pos.le).mp e with h|h
  · exact ⟨2*j+1,⟨j,rfl⟩,by rw [h]; push_cast; field_simp⟩
  refine ⟨2*(j-1)+1,⟨j-1,rfl⟩,?_⟩
  rw [h]
  push_cast [Nat.cast_sub pj]
  field_simp
  ring

theorem SideFrame.free (f : SideFrame S e u v) (body : Body S) (sym : -S = S)
    (shape : e '' S = hex) (j : ℕ) (pj : 0 < j) :
    ∀ b : ℝ, b ∈ Icc (-1:ℝ) 1 → ∀ z ∈ sphere (0:ℂ) π,
      layer u v (exponentialTransform S) j b z ≠ 0 := by
  intro b hb z hz hit
  rw [layer_eq] at hit
  obtain ⟨T,eq,law⟩ := chord_zeros body sym
  obtain ⟨real,phase⟩ := law _ (f.sector_one body shape b hb)
  obtain ⟨n,odd,level⟩ := boundary_level pj hz (real _ hit)
  rw [level] at hit
  have sub : S.extremePoints ℝ ⊆ T := by
    rw [eq]
    exact extremePoints_convexHull_subset (𝕜 := ℝ)
  have ph := phase n hit
  rw [dir,smul_add,smul_smul,smul_smul] at ph
  obtain ⟨i,k,hi,hk,even⟩ := hex_phase sub f shape ph
  have en : (n:ℤ) = i+k := by
    have t : (n:ℝ) = (i:ℝ)+k := by linarith
    exact_mod_cast t
  obtain ⟨a,ha⟩ := even
  obtain ⟨b,hb⟩ := odd
  omega

end Matheron.DoubleTilt.Turn
