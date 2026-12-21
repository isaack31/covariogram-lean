import LensEdges

open Set Filter MeasureTheory
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Fibre.Modes.Horizontal

variable {D V : Set Base} {n : RealTest}

/-- Near a given direction, at least one maximizing vertex stays on
the original exposed face. Strict inequalities persist on a finite set. -/
private theorem stable_peak (fin : V.Finite) (shape : D = convexHull ℝ V)
    (ne : D.Nonempty) (n : RealTest) :
    ∀ᶠ u in 𝓝 n, ∃ p ∈ contacts D u, p ∈ contacts D n := by
  have nv : V.Nonempty := convexHull_nonempty_iff.mp (shape ▸ ne : (convexHull ℝ V).Nonempty)
  have pick (u : RealTest) : ∃ p ∈ V, p ∈ contacts D u := by
    obtain ⟨p,hp,hi⟩ := fin.isCompact.exists_isMaxOn nv u.continuous.continuousOn
    rw [shape]
    refine ⟨p,hp,subset_convexHull ℝ V hp,?_⟩
    exact fun _ hx => convexHull_min (t := u ⁻¹' Iic (u p))
      (fun _ hz => hi hz) ((convex_Iic _).linear_preimage u.toLinearMap) hx
  obtain ⟨a,_,ha⟩ := pick n
  have good : ∀ᶠ u in 𝓝 n, ∀ p ∈ V, p ∈ contacts D u → p ∈ contacts D n := by
    apply fin.eventually_all.mpr
    intro p hp
    by_cases h : n p < n a
    · have hlt : ∀ᶠ u : RealTest in 𝓝 n, u p < u a :=
        (isOpen_lt (show Continuous (fun u : RealTest => u p) by fun_prop)
          (show Continuous (fun u : RealTest => u a) by fun_prop)).eventually_mem h
      exact hlt.mono (fun _ lt m => (lt.not_ge (m.2 a ha.1)).elim)
    · exact Eventually.of_forall (fun _ m => ⟨m.1,fun x hx => (ha.2 x hx).trans (not_lt.mp h)⟩)
  filter_upwards [good] with u hu
  obtain ⟨p,hp,pk⟩ := pick u
  exact ⟨p,pk,hu p hp pk⟩

private def centresAt (D : Set Base) (c : Base) :=
  interior {n : RealTest | ∃ p ∈ contacts D n, ∃ q ∈ contacts D (-n), n c = n p + n q}

private theorem centre_unique {a b : Base} (ha : n ∈ centresAt D a) (hb : n ∈ centresAt D b) :
    a = b := by
  have same : ∀ᶠ u in 𝓝 n, u a = u b := by
    filter_upwards [mem_interior_iff_mem_nhds.mp ha,mem_interior_iff_mem_nhds.mp hb]
      with u ⟨p,x,q,y,e⟩ ⟨r,z,s,w,f⟩
    have ep := le_antisymm (z.2 p x.1) (x.2 r z.1)
    have eq : u q = u s := by simpa using le_antisymm (w.2 q y.1) (y.2 s w.1)
    rw [e,f,ep,eq]
  have eq (m : RealTest) : m a = m b := by
    have lim : Tendsto (fun t : ℝ => n + t • m) (𝓝[>] 0) (𝓝 n) := by
      have g : Continuous (fun t : ℝ => n + t • m) := by fun_prop
      simpa using (g.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t,ht,e⟩ := (pos.and (lim.eventually same)).exists
    rw [add_apply,add_apply,smul_apply,smul_apply,same.self_of_nhds] at e
    exact mul_left_cancel₀ ht.ne' (add_left_cancel e)
  exact Prod.ext (eq (ContinuousLinearMap.fst ℝ ℝ ℝ)) (eq (ContinuousLinearMap.snd ℝ ℝ ℝ))

/-- The centres of a polygon glue on an open half-plane of normals.
Opposite directions then give the other half. Directions on the dividing
line follow by continuity, without any hypothesis on those two faces. -/
theorem centre_of_faces_off (k : IsCompact D) (b : Convex ℝ D)
    (full : (interior D).Nonempty) (poly : ∃ V : Set Base, V.Finite ∧ D = convexHull ℝ V)
    {z : Base} (hn : 0 < n z)
    (pairs : ∀ u : RealTest, 0 < u z → ∃ s : Base, ∀ x, x ∈ contacts D u ↔ s-x ∈ contacts D (-u)) :
    ∃ s : Base, ∀ x, x ∈ D ↔ s-x ∈ D := by
  obtain ⟨V,fin,shape⟩ := poly
  have ne := full.mono interior_subset
  let R : Set RealTest := {u | 0 < u z}
  have conn : IsPreconnected R :=
    (convex_halfSpace_gt (f := fun m : RealTest => m z)
      (by constructor <;> intros <;> simp) 0).isPreconnected
  have cover (n : RealTest) (hn : 0 < n z) : ∃ s, n ∈ centresAt D s := by
    obtain ⟨s,sym⟩ := pairs n hn
    refine ⟨s,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [stable_peak fin shape ne n,continuous_neg.continuousAt.eventually
      (stable_peak fin shape ne (-n))] with u hu hv
    obtain ⟨p,hp,j⟩ := hu
    obtain ⟨q,hq,l⟩ := hv
    refine ⟨p,hp,q,hq,?_⟩
    have m : s-q ∈ contacts D n := (sym _).mpr (by simpa using l)
    have i := hp.2 (s-q) m.1
    have t : u q ≤ u (s-p) := by simpa only [neg_apply,neg_le_neg_iff] using hq.2 (s-p) ((sym p).mp j).1
    rw [map_sub] at i t
    linarith
  obtain ⟨s,hs⟩ := cover n hn
  let U := ⋃ t : Base, ⋃ (_ : t ≠ s), centresAt D t
  have dis : Disjoint (centresAt D s) U := by
    apply Set.disjoint_left.mpr
    intro u hu h
    obtain ⟨t,ht⟩ := mem_iUnion.mp h
    obtain ⟨neq,g⟩ := mem_iUnion.mp ht
    exact neq (centre_unique g hu)
  have both : R ⊆ centresAt D s ∪ U := by
    intro u h
    obtain ⟨t,ht⟩ := cover u h
    by_cases same : t = s
    · exact Or.inl (same ▸ ht)
    · exact Or.inr (mem_iUnion.mpr ⟨t,mem_iUnion.mpr ⟨same,ht⟩⟩)
  have global := conn.subset_left_of_subset_union
    (show IsOpen (centresAt D s) from isOpen_interior)
    (isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => isOpen_interior))) dis both ⟨n,hn,hs⟩
  have inv (x : Base) (hx : x ∈ D) : s-x ∈ D := by
    have cmp (u : RealTest) (hu : u z ≠ 0) : ∃ a ∈ D, u (s-x) ≤ u a := by
      rcases lt_or_gt_of_ne hu with lo | hi
      · obtain ⟨p,hp,q,hq,e⟩ := interior_subset (global (a := -u) (by
          change 0 < (-u) z
          simpa using lo))
        have g : u p ≤ u x := by simpa using hp.2 x hx
        refine ⟨q,hq.1,?_⟩
        simp only [neg_apply] at e
        rw [map_sub]
        linarith
      obtain ⟨p,hp,q,hq,e⟩ := interior_subset (global (a := u) hi)
      have g : u q ≤ u x := by simpa using hq.2 x hx
      refine ⟨p,hp.1,?_⟩
      rw [map_sub]
      linarith
    by_contra no
    obtain ⟨u,t,lt,gt⟩ := geometric_hahn_banach_closed_point b k.isClosed no
    by_cases hz : u z = 0
    · obtain ⟨p,_,max⟩ := k.exists_isMaxOn ne n.continuous.continuousOn
      have gap : ∀ᶠ c : ℝ in 𝓝[>] 0, t+c*n p < u (s-x) + c*n (s-x) := by
        apply Eventually.filter_mono nhdsWithin_le_nhds
        exact (isOpen_lt (show Continuous (fun c : ℝ => t+c*n p) by fun_prop)
          (show Continuous (fun c : ℝ => u (s-x)+c*n (s-x)) by fun_prop)).eventually_mem
          (by simpa using gt)
      obtain ⟨c,hc,g⟩ := ((show ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c from self_mem_nhdsWithin).and gap).exists
      obtain ⟨a,ha,e⟩ := cmp (u+c • n) (by
        rw [add_apply,smul_apply,hz,zero_add,smul_eq_mul]
        exact (mul_pos hc hn).ne')
      rw [add_apply,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul] at e
      exact g.not_ge (e.trans (add_le_add (lt _ ha).le (mul_le_mul_of_nonneg_left (max ha) hc.le)))
    obtain ⟨a,ha,e⟩ := cmp u hz
    exact e.not_gt ((lt a ha).trans gt)
  exact ⟨s,fun x => ⟨inv x,fun h => sub_sub_cancel s x ▸ inv _ h⟩⟩

/-- For a polygon the centres attached to opposite faces glue across
all nonzero directions, by the half-plane argument. -/
theorem centre_of_faces (k : IsCompact D) (b : Convex ℝ D)
    (full : (interior D).Nonempty) (poly : ∃ V : Set Base, V.Finite ∧ D = convexHull ℝ V)
    (pairs : ∀ n : RealTest, n ≠ 0 → ∃ s : Base, ∀ x, x ∈ contacts D n ↔ s-x ∈ contacts D (-n)) :
    ∃ s : Base, ∀ x, x ∈ D ↔ s-x ∈ D := by
  apply centre_of_faces_off k b full poly (n := ContinuousLinearMap.fst ℝ ℝ ℝ) (z := (1,0))
    (show (0:ℝ) < 1 from zero_lt_one)
  intro u hu
  exact pairs u (by intro h; simp [h] at hu)

end Matheron.Fibre.Modes.Horizontal
