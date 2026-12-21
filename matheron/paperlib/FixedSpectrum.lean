import ContactSpectrum

/-! A planar probability measure on the boundary of the sum must
annihilate a common frequency with its area measure on every line
that sees the moving section. Full-dimensional sections therefore
rule out a parallelogram sum, including at a fixed point. -/
open Set Filter Matheron.FourRays
open scoped Topology Pointwise
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
variable {C S : Set X}

theorem SharedLines.no_four_hull (h : SharedLines C S)
    (wide : Body C) (body : Body S) : ¬ FourHull S := by
  intro hull
  obtain ⟨e,c,sq⟩ := square_of_hull body (by rw [finrank_euclideanSpace_fin]) hull
  have z : ((0,0) : ℝ × ℝ) ∈ unitSquare := ⟨⟨le_rfl,zero_le_one⟩,⟨le_rfl,zero_le_one⟩⟩
  have o : ((1,1) : ℝ × ℝ) ∈ unitSquare := ⟨⟨zero_le_one,le_rfl⟩,⟨zero_le_one,le_rfl⟩⟩
  rw [← sq] at z o
  obtain ⟨x,_,ex⟩ := z
  obtain ⟨y,_,ey⟩ := o
  have step : e (y-x) = (1,1) := by
    change e x-c = 0 at ex
    rw [map_sub,sub_eq_zero.mp ex]
    exact ey
  obtain ⟨p,hp⟩ := wide.full
  have cont : Continuous (fun t : ℝ => p + t • (y-x)) := by fun_prop
  have lim : Tendsto (fun t : ℝ => p + t • (y-x)) (𝓝[>] 0) (𝓝 p) := by
    simpa using (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,pt,ht⟩ := (pos.and (lim.eventually (mem_interior_iff_mem_nhds.mp hp))).exists
  have shift : e (p+t • (y-x)) = e p + (t,t) := by
    rw [map_add,map_smul,step]
    simp
  apply h.not_parallelogram body.compact e c sq
  · exact ⟨p,interior_subset hp,p+t • (y-x),ht,by simp [shift,pt.ne']⟩
  exact ⟨p,interior_subset hp,p+t • (y-x),ht,by simp [shift,pt.ne']⟩

end Matheron.Boundary
