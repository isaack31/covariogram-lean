import RectangleMix

/-! A thin column cannot coexist with a comparable full rectangle.
Remove the transform of the thin column near zero before evaluating
at the first zero of the widest rectangle. -/
open Set Filter Matheron.Contact Matheron.Boundary Matheron.Fibre Matheron.FourRays
open scoped Pointwise Topology
noncomputable section
namespace Matheron.DoubleTilt.Rectangles
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Frame" => (X ≃L[ℝ] (ℝ × ℝ))
variable {I J : Set (X × X)} {F : Family I} {G : Family J}
    {A B : Set X} {a b : ℝ} {e : Frame} {r : X →ₗ[ℝ] X}

open MeasureTheory Matheron.Boundary.Endpoint Matheron.Liu

private theorem cancel_rod {u v z : X} (au : Body (rod u+A)) (av : Body (rod v+A))
    (zu : Body (rod u+rod z)) (zv : Body (rod v+rod z))
    (h : FourSum (rod u) (rod v) A (rod z)) (w : X →L[ℝ] ℂ) :
    Fibre.laplace (rod u+A) w * (uniform v w * volume.real (rod v+rod z)) =
    uniform u w * volume.real (rod u+rod z) * Fibre.laplace (rod v+A) w := by
  let f (t : ℂ) := Fibre.laplace (rod u+A) (t • w) *
    (uniform v (t • w) * volume.real (rod v+rod z))
  let g (t : ℂ) := uniform u (t • w) * volume.real (rod u+rod z) *
    Fibre.laplace (rod v+A) (t • w)
  have tr {S : Set X} (b : Body S) :
      AnalyticOnNhd ℂ (fun t : ℂ => Fibre.laplace S (t • w)) univ :=
    fun t _ => (transform_entire b _ (mem_univ _)).comp
      (show AnalyticAt ℂ (fun x : ℂ => x • w) t from analyticAt_id.smul analyticAt_const)
  have a (x) : AnalyticOnNhd ℂ (fun t : ℂ => uniform x (t • w)) univ :=
    fun t _ => (differentiable_uniform x w).analyticAt t
  have af : AnalyticOnNhd ℂ f univ := (tr au).mul ((a v).mul analyticOnNhd_const)
  have ag : AnalyticOnNhd ℂ g univ := ((a u).mul analyticOnNhd_const).mul (tr av)
  have near : f =ᶠ[𝓝 0] g := by
    have nz : uniform z ((0:ℂ) • w) ≠ 0 := by
      have q : (0:ℂ) • w = 0 := by ext1 x; exact zero_mul _
      rw [q,uniform_zero]
      exact one_ne_zero
    filter_upwards [(a z).continuous.continuousAt.eventually_ne nz] with t ht
    have eq := h (t • w)
    rw [rod_transform zv,rod_transform zu] at eq
    apply mul_right_cancel₀ ht
    unfold f g
    linear_combination eq
  simpa only [f,g,one_smul] using congrFun (af.eq_of_eventuallyEq ag near) 1

theorem full_of_comparable (grid : CentredGrid F G) (r : F.Repeats)
    (thin : ∀ i, ¬ (interior (F.sets i)).Nonempty) (two : TwoSegments e F)
    {j l : G.idx} (cmp : G.Comparable j l)
    (full : (interior (G.sets j)).Nonempty) (s : InFrame e (G.sets j) a b) :
    (interior (G.sets l)).Nonempty := by
  by_contra small
  obtain ⟨p,q,hp,hq,⟨i,x⟩,⟨k,y⟩,_⟩ := two
  obtain ⟨u,_,hu⟩ := thin_row i (thin i) small (grid.body i l)
  obtain ⟨v,_,hv⟩ := thin_row k (thin k) small (grid.body k l)
  obtain ⟨z,_,hz⟩ := thin_row l small (thin i) (grid.swap.body l i)
  have au := grid.body i j
  have av := grid.body k j
  have zu := grid.body i l
  have zv := grid.body k l
  have h := (grid.rectangle (i := i) (k := k) (.inl r) cmp).1
  have body : Body (G.sets j) := ⟨(G.shape j).convex,(G.shape j).isCompact,full⟩
  have ab := (s.pos body).1
  obtain ⟨w,zero,off⟩ := (x.add s).first_zero au
  have uv := (x.add y).body ((F.shape i).isCompact.add (F.shape k).isCompact)
    ((F.shape i).convex.add (F.shape k).convex) (by simpa using hp) (by simpa using hq)
  have nz := off (x.add y) uv (by linarith)
  have nz' := off (y.add s) av (by linarith)
  rw [hu,hv] at uv nz
  rw [hu] at au zero
  rw [hv] at av nz'
  rw [hu,hz] at zu
  rw [hv,hz] at zv
  rw [hu,hv,hz] at h
  have c := cancel_rod au av zu zv h w
  rw [zero,zero_mul] at c
  rw [rod_transform uv] at nz
  exact mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul nz)
    (Complex.ofReal_ne_zero.mpr (vol_pos zu).ne')) nz' c.symm

end Matheron.DoubleTilt.Rectangles
