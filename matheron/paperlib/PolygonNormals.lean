import FaceAxes

/-! Two independent directions of unequal opposite lengths are forced
by lack of a centre. We only need one comparison on an open half-plane
after the first direction has been found. -/
open Set
open scoped Pointwise
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal
variable {D : Set Base} {n τ : RealTest}

private def Match (D : Set Base) (u : RealTest) :=
  ∃ s : Base, ∀ x, x ∈ contacts D u ↔ s-x ∈ contacts D (-u)

private theorem tangent_vector (k : IsCompact D) (ne : D.Nonempty)
    (len : faceSpan D (-n) τ < faceSpan D n τ) : ∃ z, n z = 0 ∧ 0 < τ z := by
  obtain ⟨a,ha,b,hb,_,e⟩ := face_extrema k ne n τ
  obtain ⟨p,hp,q,_,range,f⟩ := face_extrema k ne (-n) τ
  have pq := (range _ hp).2
  rw [e,f] at len
  exact ⟨b-a,by rw [map_sub,contact_value hb ha,sub_self],by rw [map_sub];linarith⟩

private theorem new_axes (axes : ∀ a b, n a = n b → τ a = τ b → a = b)
    {z : Base} (hz : n z = 0) (pos : 0 < τ z)
    {m : RealTest} (hm : 0 < m z) :
    ∀ a b, n a = n b → m a = m b → a = b := by
  intro a b en em
  let c := τ (a-b) / τ z
  have h : a-b = c • z := by
    apply axes
    · rw [map_sub,en,sub_self,map_smul,hz,smul_zero]
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ pos.ne']
  have p := congrArg m h
  rw [map_sub,em,sub_self,map_smul,smul_eq_mul] at p
  have zero := (mul_eq_zero.mp p.symm).resolve_right hm.ne'
  exact sub_eq_zero.mp (by rw [h,zero,zero_smul])

theorem Polygonal.two_normals (poly : Polygonal D) (k : IsCompact D) (cv : Convex ℝ D)
    (full : (interior D).Nonempty) (asym : ¬ ∃ s : Base, ∀ x, x ∈ D ↔ s-x ∈ D) :
    ∃ n m : RealTest, (∀ a b, n a = n b → m a = m b → a = b) ∧
      faceSpan D n m ≠ faceSpan D (-n) m ∧ faceSpan D m n ≠ faceSpan D (-m) n := by
  have ne := full.mono interior_subset
  have first : ∃ n : RealTest, n ≠ 0 ∧ ¬ Match D n := by
    by_contra! h
    exact asym (centre_of_faces k cv full poly h)
  obtain ⟨n,hn,bad⟩ := first
  obtain ⟨τ,axes⟩ := transverse hn
  have diff : faceSpan D n τ ≠ faceSpan D (-n) τ :=
    fun e => bad (faces_of_eq_span k cv ne axes e)
  have tangent : ∃ z, n z = 0 ∧ 0 < τ z := by
    rcases lt_or_gt_of_ne diff with h | h
    · have h' : faceSpan D (- -n) τ < faceSpan D (-n) τ := by rwa [neg_neg]
      simpa only [neg_apply,neg_eq_zero] using tangent_vector k ne h'
    exact tangent_vector k ne h
  obtain ⟨z,hz,pos⟩ := tangent
  have second : ∃ m : RealTest, 0 < m z ∧ ¬ Match D m := by
    by_contra! h
    exact asym (centre_of_faces_off k cv full poly pos h)
  obtain ⟨m,hm,fail⟩ := second
  have both := new_axes axes hz pos hm
  exact ⟨n,m,both,fun eq => bad (faces_of_eq_span k cv ne both eq),
    fun eq => fail (faces_of_eq_span k cv ne (fun a b i j => both a b j i) eq)⟩

end Matheron.Fibre.Modes.Horizontal
