import HalfChords
import ProfileGraph

/-! A convergent sequence of total widths needs just one further
subsequence. The opposite half length is determined by subtraction. -/
open Set Filter MeasureTheory Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Matheron.Contact
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {K : Set Plane} {n : ℕ → Plane} {h l : ℕ → ℝ} {C δ : ℝ} {L : ℝ → ℝ}

/-- The charts are fixed in advance. The same subsequence works at every
positive depth and records the two endpoints of the actual sections. -/
theorem extract_sides (A : ∀ i, SideChart K (n i) δ C) (pd : 0 < δ)
    (ph : ∀ i, 0 < h i) (pl : ∀ i, 0 < l i) (zero : Tendsto h atTop (𝓝 0))
    (lim : ∀ u > 0, Tendsto (fun i => rescaledChord K (n i) (h i) (l i) u) atTop (𝓝 (L u))) :
    ∃ (τ : ℕ → ℕ) (d : ChordSides), StrictMono τ ∧ ∀ u > 0,
      d.left u + d.right u = L u ∧
      Tendsto (fun j => (A (τ j)).left (h (τ j)*u) / l (τ j)) atTop (𝓝 (d.left u)) ∧
      Tendsto (fun j => (A (τ j)).right (h (τ j)*u) / l (τ j)) atTop (𝓝 (d.right u)) := by
  let W (i : ℕ) (u : ℝ) := rescaledChord K (n i) (h i) (l i) u
  let U (i : ℕ) (u : ℝ) := (A i).left (h i*u) / l i
  let V (i : ℕ) (u : ℝ) := (A i).right (h i*u) / l i
  let f (i : ℕ) (u : ℝ) := if h i*u ∈ Ioc 0 δ then U i u else 0
  let M (u : ℝ) := sSup (Set.range fun i => W i u)
  have sm (u : ℝ) (pu : 0 < u) : ∀ᶠ i in atTop, h i*u ∈ Ioc 0 δ := by
    have e : Tendsto (fun i => h i*u) atTop (𝓝 0) := by simpa using zero.mul_const u
    exact (e.eventually (gt_mem_nhds pd)).mono fun i hi => ⟨mul_pos (ph i) pu,hi.le⟩
  have split (i u) (hu : h i*u ∈ Ioc 0 δ) :
      0 ≤ U i u ∧ 0 ≤ V i u ∧ U i u + V i u = W i u := by
    obtain ⟨p,q,_,_,_,e⟩ := (A i).ends _ hu
    exact ⟨div_nonneg p (pl i).le,div_nonneg q (pl i).le,by
      unfold U V W rescaledChord
      rw [← add_div,e]⟩
  have bound (i u) (pu : 0 < u) : f i u ∈ Icc 0 (M u) := by
    have le : W i u ≤ M u := le_csSup (lim u pu).bddAbove_range ⟨i,rfl⟩
    unfold f
    split_ifs with hu
    · obtain ⟨p,q,e⟩ := split i u hu
      exact ⟨p,(le_add_of_nonneg_right q).trans (e.trans_le le)⟩
    exact ⟨le_rfl,(div_nonneg diam_nonneg (pl i).le).trans le⟩
  have conc (x) (px : 0 < x) (y) (py : 0 < y)
      (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (eq : a+b = 1) :
      ∀ᶠ i in atTop, a*f i x+b*f i y ≤ f i (a*x+b*y) ∧
        a*V i x+b*V i y ≤ V i (a*x+b*y) := by
    filter_upwards [sm x px,sm y py] with i hx hy
    have id : h i*(a*x+b*y) = a*(h i*x)+b*(h i*y) := by ring
    have hz : h i*(a*x+b*y) ∈ Ioc 0 δ := by
      rw [id]
      exact convex_Ioc (𝕜 := ℝ) _ _ hx hy ha hb eq
    simp only [f,ite_eq_left hx,ite_eq_left hy,ite_eq_left hz,U,V,id,← mul_div_assoc,← add_div]
    exact ⟨div_le_div_of_nonneg_right ((A i).lc.2 hx hy ha hb eq) (pl i).le,
      div_le_div_of_nonneg_right ((A i).rc.2 hx hy ha hb eq) (pl i).le⟩
  obtain ⟨τ,D,mono,cc,res⟩ := concave_subsequence bound
    (fun x px y py a b ha hb e => (conc x px y py a b ha hb e).mono fun _ i => i.1)
  have cut (u) (pu : 0 < u) := mono.tendsto_atTop.eventually (sm u pu)
  have cu (u) (pu : 0 < u) : Tendsto (fun j => U (τ j) u) atTop (𝓝 (D u)) :=
    (res u pu).2.congr' ((cut u pu).mono fun _ e => ite_eq_left e)
  let G (u : ℝ) := L u - D u
  have cv (u) (pu : 0 < u) : Tendsto (fun j => V (τ j) u) atTop (𝓝 (G u)) := by
    refine (((lim u pu).comp mono.tendsto_atTop).sub (cu u pu)).congr' ?_
    filter_upwards [cut u pu] with j hj
    change W (τ j) u - U (τ j) u = V (τ j) u
    rw [← (split _ _ hj).2.2,add_sub_cancel_left]
  have rc : ConcaveOn ℝ (Ioi 0) G := by
    refine ⟨convex_Ioi _,?_⟩
    intro x hx y hy a b ha hb eq
    have hz : a*x+b*y ∈ Ioi (0:ℝ) := convex_Ioi (𝕜 := ℝ) _ hx hy ha hb eq
    exact le_of_tendsto_of_tendsto
      (((cv x hx).const_mul a).add ((cv y hy).const_mul b)) (cv _ hz)
      ((mono.tendsto_atTop.eventually (conc x hx y hy a b ha hb eq)).mono fun _ e => e.2)
  have nn (u) (pu : 0 < u) : 0 ≤ G u :=
    ge_of_tendsto (cv u pu) ((cut u pu).mono fun _ e => (split _ _ e).2.1)
  exact ⟨τ,⟨D,G,cc,rc,fun u pu => (res u pu).1.1,nn⟩,mono,fun u pu =>
    ⟨show D u + (L u - D u) = L u by abel,cu u pu,cv u pu⟩⟩

end Matheron.Contact
