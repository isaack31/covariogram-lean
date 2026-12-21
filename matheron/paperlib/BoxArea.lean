import SideExcess

/-! Transport the two middle-strip estimates together. The translation
of the inscribed rectangle may vary with the fibre. -/
open Set MeasureTheory Module Matheron.Boundary
open scoped Pointwise
noncomputable section
namespace Matheron.DoubleTilt.Rectangles
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "flipE" => ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
variable {W : Type} [NormedAddCommGroup W]

private theorem mem_copy {S : Set W} {z r : W} : z ∈ shifted S r ↔ z+r ∈ S := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa using hx
  exact fun h => ⟨z+r,h,add_sub_cancel_right _ _⟩

private theorem mem_sum_copy {U A : Set W} {z v : W} :
    z+v ∈ U + (v +ᵥ A) ↔ z ∈ U+A := by
  constructor
  · rintro ⟨x,hx,_,⟨y,hy,rfl⟩,eq⟩
    change x+(v+y) = z+v at eq
    rw [add_comm v y,← add_assoc] at eq
    exact ⟨x,hx,y,hy,add_right_cancel eq⟩
  rintro ⟨x,hx,y,hy,rfl⟩
  exact ⟨x,hx,_,⟨y,hy,rfl⟩,by dsimp only [vadd_eq_add]; abel⟩

variable [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

private theorem translated_area (l : W ≃ₗᵢ[ℝ] X) (r v : W) (S : Set X) :
    volume.real S = volume.real {z : W | l (z+r+v) ∈ S} := by
  have eq : {z : W | l (z+r+v) ∈ S} = shifted (l ⁻¹' S) (r+v) := by
    ext z
    rw [mem_copy,mem_preimage,mem_ofPred_eq,add_assoc]
  rw [eq,shifted_volume,measureReal_def,measureReal_def,
    l.measurePreserving.measure_preimage_emb l.toHomeomorph.measurableEmbedding]

private theorem translated_gap (l : W ≃ₗᵢ[ℝ] X) (f : X ≃L[ℝ] (ℝ × ℝ)) (b : ℝ)
    (T U A : Set W) (r v : W) :
    volume.real ((l '' (r +ᵥ U) + l '' (v +ᵥ A)) \ (l '' T + l '' (v +ᵥ A))) =
      volume.real ((U+A) \ shifted (T+A) r) ∧
    volume.real (middle f b (l '' T) (l '' (r +ᵥ U)) (l '' (v +ᵥ A))) =
      volume.real {z ∈ (U+A) \ shifted (T+A) r | |(f (l (z+r+v))).2| ≤ b/2} := by
  let H := (l '' (r +ᵥ U) + l '' (v +ᵥ A)) \ (l '' T + l '' (v +ᵥ A))
  have mem (z : W) : l (z+r+v) ∈ H ↔ z ∈ (U+A) \ shifted (T+A) r := by
    unfold H
    rw [← image_add,← image_add,mem_sdiff,l.injective.mem_set_image,
      l.injective.mem_set_image,mem_sdiff,mem_copy,mem_sum_copy,mem_sum_copy,
      add_comm (r +ᵥ U) A,mem_sum_copy,add_comm A U]
  constructor
  · rw [translated_area l r v]
    exact congrArg volume.real (Set.ext mem)
  rw [translated_area l r v]
  exact congrArg volume.real (Set.ext fun z => and_congr (mem z) Iff.rfl)

/-- In physical coordinates both strips capture a uniform fraction of
the total excess. Only a fixed compact bound on the fibres is needed. -/
theorem box_area {A B T D : Set W} {a b p q : ℝ} {v w : W}
    (dim : finrank ℝ W = 2) (e : W ≃L[ℝ] (ℝ × ℝ))
    (pa : 0 < a) (pb : 0 < b) (pp : 0 < p) (pq : 0 < q)
    (ht : e '' T = box a b)
    (x : (fun z => e (z+v)) '' A = box p 0) (y : (fun z => e (z+w)) '' B = box 0 q)
    (kd : IsCompact D) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (U : Set W) (r : W), Convex ℝ U → IsCompact U → U ⊆ D →
      shifted T r ⊆ U →
      let H := (U+A) \ shifted (T+A) r
      let V := (U+B) \ shifted (T+B) r
      κ * (volume.real H + volume.real V) ≤
        volume.real {z ∈ H | |(e (z+r+v)).2| ≤ b/2} +
        volume.real {z ∈ V | |(e (z+r+w)).1| ≤ a/2} := by
  let l : W ≃ₗᵢ[ℝ] X := ((stdOrthonormalBasis ℝ W).reindex (finCongr dim)).repr
  let f := l.symm.toContinuousLinearEquiv.trans e
  have coord (z : W) : f (l z) = e z := by
    change e (l.symm (l z)) = _
    rw [l.symm_apply_apply]
  have frame (R : Set W) : f '' (l '' R) = e '' R := by
    rw [image_image]
    simp only [coord]
  have tr (R : Set W) (s : W) : f '' (l '' (s +ᵥ R)) = (fun z => e (z+s)) '' R := by
    rw [frame]
    change e '' ((fun z => s+z) '' R) = _
    rw [image_image]
    exact congrArg (fun g : W → ℝ × ℝ => g '' R) (funext fun z => congrArg e (add_comm s z))
  have s : InFrame f (l '' T) a b := ⟨pa.le,pb.le,(frame T).trans ht⟩
  have i : InFrame f (l '' (v +ᵥ A)) p 0 := ⟨pp.le,le_rfl,(tr A v).trans x⟩
  have j : InFrame f (l '' (w +ᵥ B)) 0 q := ⟨le_rfl,pq.le,(tr B w).trans y⟩
  obtain ⟨M,bd⟩ := (kd.neg.add kd).exists_bound_of_continuousOn e.continuous.continuousOn
  obtain ⟨κ,pos,bound⟩ := coupled_excess s i j pa pb |M| (abs_nonneg M)
  refine ⟨κ,pos,?_⟩
  intro U r cv ku inc sub
  have nz : (0 : W) ∈ T := by
    rw [← e.injective.mem_set_image,ht,map_zero]
    exact ⟨⟨neg_nonpos.mpr pa.le,pa.le⟩,⟨neg_nonpos.mpr pb.le,pb.le⟩⟩
  have nr : -r ∈ D := inc (sub ⟨0,nz,zero_sub _⟩)
  have incl : l '' T ⊆ l '' (r +ᵥ U) := by
    apply image_mono
    intro z hz
    exact ⟨z-r,sub ⟨z,hz,rfl⟩,by dsimp only [vadd_eq_add]; abel⟩
  have kl := (ku.vadd r).image l.continuous
  have h := bound (l '' (r +ᵥ U)) ((cv.translate r).linear_image l.toLinearEquiv.toLinearMap) kl incl
    (by
      rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
      have m := bd (r+z) ⟨r,nr,z,inc hz,rfl⟩
      simpa only [coord,vadd_eq_add,Prod.norm_def,Real.norm_eq_abs,max_le_iff] using
        m.trans (le_abs_self M))
  obtain ⟨ag,am⟩ := translated_gap l f b T U A r v
  obtain ⟨bg,bm⟩ := translated_gap l (f.trans flipE) a T U B r w
  have swap (z : W) : ((f.trans flipE) (l z)).2 = (e z).1 := congrArg Prod.fst (coord z)
  rw [ag,bg,am,bm] at h
  simpa only [coord,swap] using h

end Matheron.DoubleTilt.Rectangles
