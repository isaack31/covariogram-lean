import ClusterLabels

open MeasureTheory Set Metric Filter TauCeti
open scoped FourierTransform RealInnerProductSpace Topology ENNReal ComplexConjugate BigOperators
noncomputable section
namespace Matheron.Liu

open Polynomial
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {x : W} {P Q : W → ℂ[X]} {m n j : ℕ}
variable {S : W → Multiset ℂ}

open scoped Classical in
theorem split_sum_discs {l : ℕ} (w : Fin l → ℂ) {r : ℝ}
    (disj : ∀ i j, i ≠ j → 2*r < dist (w i) (w j))
    (s : Multiset ℂ) (cov : ∀ z ∈ s, ∃ i, z ∈ ball (w i) r) (φ : ℂ → ℝ) :
    ∑ i, ((s.filter (· ∈ ball (w i) r)).map φ).sum = (s.map φ).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    obtain ⟨i,hi⟩ := cov z (Multiset.mem_cons_self _ _)
    have uniq (j : Fin l) (ne : j ≠ i) : z ∉ ball (w j) r := by
      intro hj
      rw [mem_ball] at hi hj
      linarith [disj j i ne,dist_triangle_left (w j) (w i) z]
    have part (j : Fin l) :
        (((z ::ₘ s).filter (· ∈ ball (w j) r)).map φ).sum =
          (if z ∈ ball (w j) r then φ z else 0) +
            ((s.filter (· ∈ ball (w j) r)).map φ).sum := by
      rw [Multiset.filter_cons]
      split <;> simp
    simp only [part, Finset.sum_add_distrib,Multiset.map_cons,Multiset.sum_cons]
    rw [ih (fun u hu => cov u (Multiset.mem_cons_of_mem hu)),
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ ne => ite_eq_right (uniq j ne)),
      ite_eq_left hi]

theorem trace_count (s : Multiset ℂ) (φ : ℂ → ℝ) :
    ∑' a : ℂ, (s.count a : ℝ) * φ a = (s.map φ).sum := by
  rw [tsum_eq_sum (s := s.toFinset), Finset.sum_multiset_map_count]
  · simp [nsmul_eq_mul]
  · intro a ha
    simp [Multiset.count_eq_zero.mpr (show a ∉ s by simpa using ha)]

theorem PolyAt.chart (h : PolyAt P x m) (zero : 0 ∉ (P x).roots) (R : ℝ) :
    ChartAt (fun y a => (P y).roots.count a) x R := by
  classical
  let T := (P x).roots.toFinset
  let l := Fintype.card T
  let e : Fin l ≃ T := (Fintype.equivFin T).symm
  let w := fun i : Fin l => (e i).val
  have mem (i : Fin l) : w i ∈ T := (e i).property
  have existsi (a : ℂ) (ha : a ∈ (P x).roots) : ∃ i, w i = a := by
    obtain ⟨i,hi⟩ := e.surjective ⟨a, Multiset.mem_toFinset.mpr ha⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  obtain ⟨r,hr,_,sep⟩ := TauCeti.exists_pos_closedBall_subset_and_lt_dist
    (T := T) (U := fun _ => univ) (fun _ _ => univ_mem)
  have disj (i j : Fin l) (ne : i ≠ j) : 2*r < dist (w i) (w j) :=
    sep _ (mem i) _ (mem j) (fun eq => ne (e.injective (Subtype.ext eq)))
  let B := fun i => ball (w i) r
  let A := fun i y => (P y).roots.filter (· ∈ B i)
  have each (i : Fin l) : ∃ C : Cluster x (A i x).card, ∀ᶠ y in 𝓝 x, ∀ φ : ℂ → ℝ,
      ∑ j, φ (C.root y j) = ((A i y).map φ).sum := by
    have single (a : ℂ) (ha : a ∈ (P x).roots) (bd : dist a (w i) ≤ r) : a = w i := by
      by_contra ne
      linarith [sep a (Multiset.mem_toFinset.mpr ha) _ (mem i) ne]
    have F : FiniteTraces (A i) x := by
      apply h.filtered
      intro a ha hz
      rw [show B i = ball (w i) r by rfl,frontier_ball _ hr.ne',mem_sphere] at hz
      rw [single a ha hz.le, dist_self] at hz
      exact hr.ne hz
    apply F.cluster (w := w i)
    · have hwi : w i ∈ (P x).roots := Multiset.mem_toFinset.mp (mem i)
      exact fun he => zero (he ▸ hwi)
    · intro a ha
      obtain ⟨ha',hb⟩ := Multiset.mem_filter.mp ha
      exact single a ha' (mem_ball.mp hb).le
  choose C hc using each
  have H := h.confined (U := ⋃ i, B i) (isOpen_iUnion fun _ => isOpen_ball) (by
    intro a ha
    obtain ⟨i,rfl⟩ := existsi a ha
    exact mem_iUnion.mpr ⟨i,mem_ball_self hr⟩)
  refine ⟨l,fun i => (A i x).card,C,?_⟩
  filter_upwards [H,eventually_all.mpr hc] with y hy cy φ _
  rw [trace_count, ← split_sum_discs w disj (P y).roots (fun z hz => mem_iUnion.mp (hy z hz))]
  exact Finset.sum_congr rfl fun i _ => (cy i φ).symm

end Matheron.Liu
