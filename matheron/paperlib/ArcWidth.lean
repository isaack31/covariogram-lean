import ArcMass

/-! No boundary smoothness or strict convexity is assumed. The
positive parameter r is the tangent of the original angular radius. -/
open Set
noncomputable section
namespace Matheron.Contact

variable {D : Set (ℝ × ℝ)}

theorem extreme_supports (k : IsCompact D) (ne : D.Nonempty) (t : ℝ) :
    ∃ a b, SupportsAt D a t ∧ SupportsAt D b t ∧
      ∀ u, SupportsAt D u t → a ≤ u ∧ u ≤ b := by
  let f (p : ℝ × ℝ) := t*p.1 - p.2
  have cf : Continuous f := by unfold f; fun_prop
  obtain ⟨p,hp,top⟩ := k.exists_isMaxOn ne cf.continuousOn
  let F := D ∩ {v | f v = f p}
  have nf : F.Nonempty := ⟨p,hp,rfl⟩
  have kf : IsCompact F := k.inter_right (isClosed_eq cf continuous_const)
  obtain ⟨a,ha,lo⟩ := kf.exists_isMinOn nf continuous_fst.continuousOn
  obtain ⟨b,hb,hi⟩ := kf.exists_isMaxOn nf continuous_fst.continuousOn
  have support (z : ℝ × ℝ) (hz : z ∈ F) : SupportsAt D z.1 t := by
    refine ⟨z.2,hz.1,fun v hv => (top hv).trans_eq ?_⟩
    exact (show f z = f p from hz.2).symm
  refine ⟨a.1,b.1,support a ha,support b hb,?_⟩
  rintro u ⟨h,mem,bound⟩
  have hit : (u,h) ∈ F := ⟨mem,le_antisymm (top mem) (bound p hp)⟩
  exact ⟨lo hit,hi hit⟩

def chordProjection (D : Set (ℝ × ℝ)) (h : ℝ) :=
  Prod.fst '' (D ∩ {p | p.2 = h})

def chordWidth (D : Set (ℝ × ℝ)) (h : ℝ) :=
  sSup (chordProjection D h) - sInf (chordProjection D h)

theorem chord_ends (k : IsCompact D) (cv : Convex ℝ D)
    {H h : ℝ} (top : (0,0) ∈ D) (ctr : (0,H) ∈ D) (ph : 0 < h) (deep : 2*h ≤ H) :
    ∃ U L : ℝ, (U,h) ∈ D ∧ (-L,h) ∈ D ∧ (∀ w, (w,h) ∈ D → -L ≤ w ∧ w ≤ U) ∧
      chordWidth D h = U+L := by
  have p : 0 < H := by linarith
  have zero : ((0:ℝ),h) ∈ D := by
    have mem := cv top ctr (sub_nonneg.mpr ((div_le_one p).mpr (by linarith : h ≤ H)))
      (div_pos ph p).le (sub_add_cancel 1 (h/H))
    simpa [smul_eq_mul,div_mul_cancel₀ _ p.ne'] using mem
  let I := chordProjection D h
  have ki : IsCompact I :=
    (k.inter_right (isClosed_eq continuous_snd continuous_const)).image continuous_fst
  have ne : I.Nonempty := ⟨0,(0,h),⟨zero,rfl⟩,rfl⟩
  have hit (x : ℝ) (hx : x ∈ I) : (x,h) ∈ D := by
    obtain ⟨⟨a,b⟩,⟨mem,e⟩,rfl⟩ := hx
    change b = h at e
    exact e ▸ mem
  refine ⟨sSup I,-sInf I,hit _ (ki.sSup_mem ne),?_,?_,?_⟩
  · rw [neg_neg]
    exact hit _ (ki.sInf_mem ne)
  · intro w hw
    have hw' : w ∈ I := ⟨(w,h),⟨hw,rfl⟩,rfl⟩
    rw [neg_neg]
    exact ⟨csInf_le ki.bddBelow hw',le_csSup ki.bddAbove hw'⟩
  · exact sub_eq_add_neg _ _

/-- In coordinates (a,h) the original horizontal coordinate is
a-qh. The original support functional u(a-qh)-h has slope u/(1+qu)
in the new coordinates whenever 1+qu is positive. -/
def angularGraphMass (D : Set (ℝ × ℝ)) (q r : ℝ) :=
  graphMass D q (-(r/(1-q*r))) (r/(1+q*r))

theorem chord_graph_estimate (k : IsCompact D) (cv : Convex ℝ D)
    {H h r q : ℝ} (top : (0,0) ∈ D) (ctr : (0,H) ∈ D)
    (above : ∀ p ∈ D, 0 ≤ p.2) (ph : 0 < h) (deep : 2*h ≤ H)
    (pr : 0 < r) (small : 2*r ≤ 1) (shear : 4*|q| * r ≤ 1) :
    (1/8)*min (angularGraphMass D q r) (h/r) ≤ chordWidth D h ∧
      chordWidth D h ≤ 4*(angularGraphMass D q r + h/r) := by
  have abs : |q*r| ≤ 1/4 := by rw [abs_mul,abs_of_pos pr]; linarith
  obtain ⟨lo,hi⟩ := abs_le.mp abs
  have frac (u : ℝ) (hu : 1/2 ≤ u) (hv : u ≤ 2) : r/2 ≤ r/u ∧ r/u ≤ 2*r := by
    have pu : 0 < u := by linarith
    rw [le_div_iff₀ pu, div_le_iff₀ pu]
    constructor <;> nlinarith
  let s := r/(1-q*r)
  let t := r/(1+q*r)
  have hs : r/2 ≤ s ∧ s ≤ 2*r := frac _ (by linarith) (by linarith)
  have ht : r/2 ≤ t ∧ t ≤ 2*r := frac _ (by linarith) (by linarith)
  have upper := max_le hs.2 ht.2
  obtain ⟨_,a,_,l,left⟩ := extreme_supports k ⟨_,top⟩ (-s)
  obtain ⟨b,_,u,_,right⟩ := extreme_supports k ⟨_,top⟩ t
  obtain ⟨U,L,pt,pt',ends,eq⟩ := chord_ends k cv top ctr ph deep
  rw [eq]
  apply cap_from_graph (x := b) (y := -a) (s := s) (t := t) k cv top ctr ph pr deep above
    ht.1 (by linarith [ht.2]) hs.1 (by linarith [hs.2]) (by simpa using l) u
    (fun z hz => by simpa using (left z hz).2) (fun z hz => (right z hz).1)
    (upper.trans small) _ pt pt' ends
  linarith only [mul_le_mul_of_nonneg_left upper (abs_nonneg q),shear]

end Matheron.Contact
