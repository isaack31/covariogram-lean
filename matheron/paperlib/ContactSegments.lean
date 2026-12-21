import ContactLaplace

/-! The segment exception to the four-sum comparison. We use planar
Lebesgue area of actual Minkowski sums, so determinants do not have to
be supplied as a separate hypothesis. -/
open Set MeasureTheory Module ConvexBody Matheron.Mean Matheron.Boundary
open scoped Pointwise
noncomputable section
namespace Matheron.Contact

def rod (a : Plane) := segment ℝ (-a) a
def wedge (a b : Plane) := a 0 * b 1 - b 0 * a 1

private theorem shifted_rod (a : Plane) :
    rod a = (fun u => -a + u) '' segment ℝ 0 (a+a) := by
  rw [segment_translate_image,add_zero,neg_add_cancel_left]
  rfl

theorem rod_area (a b : Plane) : volume.real (rod a + rod b) = 4 * |wedge a b| := by
  let v : Fin 2 → Plane := ![a+a,b+b]
  have pre : (fun x => -(a+b)+x) ⁻¹' (rod a + rod b) = parallelepiped v := by
    rw [parallelepiped_eq_sum_segment,Fin.sum_univ_two,shifted_rod a,shifted_rod b]
    ext x
    constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,_,⟨w,hw,rfl⟩,e⟩
      refine ⟨u,hu,w,hw,add_left_cancel (a := -(a+b)) ?_⟩
      change -a + u + (-b + w) = -(a+b) + x at e
      change -(a+b) + (u+w) = -(a+b) + x
      rw [← e]
      abel
    · rintro ⟨u,hu,w,hw,rfl⟩
      refine ⟨_,⟨u,hu,rfl⟩,_,⟨w,hw,rfl⟩,?_⟩
      change -a + u + (-b + w) = -(a+b) + (u+w)
      abel
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have det : e.toBasis.det v = 4 * wedge a b := by
    rw [Basis.det_apply, Matrix.det_fin_two]
    change (a+a) 0 * (b+b) 1 - (b+b) 0 * (a+a) 1 = _
    simp only [PiLp.add_apply,wedge]
    ring
  rw [measureReal_def,← measure_preimage_add volume (-(a+b)) (rod a + rod b),pre,
    ← e.addHaar_eq_volume,Measure.addHaar_parallelepiped,det,ENNReal.toReal_ofReal (abs_nonneg _),
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]

variable {a c b d : Plane}

theorem wedge_ratio (fs : FourSum (rod a) (rod c) (rod b) (rod d)) :
    |wedge a b| * |wedge c d| = |wedge a d| * |wedge c b| := by
  have eq := fs.volumes
  simp only [rod_area] at eq
  linear_combination eq / 16

private theorem parallel (ac : wedge a c ≠ 0)
    (h : wedge a b * wedge c d = wedge a d * wedge c b) : wedge b d = 0 := by
  apply (mul_eq_zero.mp (show wedge a c * wedge b d = 0 by
    unfold wedge at *
    linear_combination h)).resolve_left ac

private def ratioAt (a c b : Plane) (s : ℝ) : Prop := wedge a b = s * wedge c b

private theorem ratios {κ : Type*} (B : κ → Plane) (j : κ)
    (pos : ∀ k, 0 < volume.real (rod a + rod (B k)))
    (pos' : ∀ k, 0 < volume.real (rod c + rod (B k)))
    (grid : ∀ k, FourSum (rod a) (rod c) (rod (B j)) (rod (B k))) :
    ∃ t : ℝ, 0 < t ∧ ∀ k, ratioAt a c (B k) t ∨ ratioAt a c (B k) (-t) := by
  have h := pos j
  have g := pos' j
  rw [rod_area] at h g
  refine ⟨|wedge a (B j)| / |wedge c (B j)|,div_pos (by linarith) (by linarith),fun k => ?_⟩
  have id : |wedge a (B k)| = |wedge a (B j)| / |wedge c (B j)| * |wedge c (B k)| := by
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff (by linarith : |wedge c (B j)| ≠ 0)).mpr (wedge_ratio (grid k)).symm
  let t := |wedge a (B j)| / |wedge c (B j)|
  have ht : 0 < t := div_pos (by linarith) (by linarith)
  have factor : |wedge a (B k)| = |t * wedge c (B k)| := by
    rw [abs_mul,abs_of_pos ht]
    exact id
  simpa only [ratioAt, neg_mul] using abs_eq_abs.mp factor

/-- Two distinct first directions leave just two lines for the other
family. In the first basis the slopes of these lines are opposite. -/
theorem two_lines {κ : Type*} (B : κ → Plane) (j : κ)
    (pos : ∀ k, 0 < volume.real (rod a + rod (B k)))
    (pos' : ∀ k, 0 < volume.real (rod c + rod (B k)))
    (grid : ∀ k, FourSum (rod a) (rod c) (rod (B j)) (rod (B k))) :
    ∃ t : ℝ, 0 < t ∧ ∀ k, wedge (a + t • c) (B k) = 0 ∨ wedge (a - t • c) (B k) = 0 := by
  obtain ⟨t,ht,atSlope⟩ := ratios B j pos pos' grid
  refine ⟨t,ht,fun k => ?_⟩
  rcases atSlope k with e|e
  · right
    simp only [ratioAt,wedge,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul] at e ⊢
    linear_combination e
  · left
    simp only [ratioAt,wedge,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at e ⊢
    linear_combination e

/-- If parallel segments within a family coincide, any two distinct
members exhaust it. The two rows need only be transverse. -/
theorem two_rods {κ : Type*} (B : κ → Plane) (j l : κ)
    (ac : wedge a c ≠ 0) (diff : rod (B j) ≠ rod (B l))
    (unique : ∀ i k, wedge (B i) (B k) = 0 → rod (B i) = rod (B k))
    (pos : ∀ k, 0 < volume.real (rod a + rod (B k)))
    (pos' : ∀ k, 0 < volume.real (rod c + rod (B k)))
    (grid : ∀ k, FourSum (rod a) (rod c) (rod (B j)) (rod (B k))) (k : κ) :
    rod (B k) = rod (B j) ∨ rod (B k) = rod (B l) := by
  obtain ⟨_,_,pick⟩ := ratios B j pos pos' grid
  have same {s : ℝ} {u v : κ} (p : ratioAt a c (B u) s) (q : ratioAt a c (B v) s) :
      rod (B u) = rod (B v) := by
    apply unique
    apply parallel ac
    unfold ratioAt at p q
    rw [p,q]
    ring
  rcases pick j with p|p <;> rcases pick l with q|q
  · exact (diff (same p q)).elim
  · exact (pick k).imp (fun h => same h p) (fun h => same h q)
  · exact (pick k).symm.imp (fun h => same h p) (fun h => same h q)
  · exact (diff (same p q)).elim

/-- With two distinct segments on each side and at most one segment
per direction on each side, the two selected pairs exhaust the ranges. -/
theorem matrix_segments {ι κ : Type*} {x : ι → ℝ} {y : κ → ℝ}
    (A : ι → Plane) (B : κ → Plane) {d e : ℕ} {r : ι} {b : κ}
    (grid : ContactMatrix x y (rod ∘ A) (rod ∘ B) d e)
    (body : ∀ i j, Body (rod (A i) + rod (B j)))
    (row : Copies x (rod ∘ A) r ((d+1)*e+1)) (col : Copies y (rod ∘ B) b (d+1))
    (ra : ∀ i k, wedge (A i) (A k) = 0 → rod (A i) = rod (A k))
    (rb : ∀ j l, wedge (B j) (B l) = 0 → rod (B j) = rod (B l))
    {i k : ι} {j l : κ} (da : rod (A i) ≠ rod (A k)) (db : rod (B j) ≠ rod (B l)) :
    (∀ m, rod (A m) = rod (A i) ∨ rod (A m) = rod (A k)) ∧
    (∀ n, rod (B n) = rod (B j) ∨ rod (B n) = rod (B l)) := by
  have pos (u v) := Liu.vol_pos (body u v)
  have rev (v u) : 0 < volume.real (rod (B v) + rod (A u)) := by
    rw [add_comm]
    exact pos u v
  have fs := grid.fourSum body row col
  exact ⟨two_rods A i k (fun h => db (rb j l h)) da ra (rev j) (rev l)
    (fun m => (fs i m j l).swap),
    two_rods B j l (fun h => da (ra i k h)) db rb (pos i) (pos k) (fun n => fs i k j n)⟩

end Matheron.Contact
