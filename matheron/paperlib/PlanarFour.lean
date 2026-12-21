import HausdorffLaplace

/-! Second descent of the four-sum identity. The two planar contacts
can have unrelated shapes and zero area. One residual set works for
all admissible pairs of vertical summands. -/
open Set MeasureTheory Filter Matheron.Contact Matheron.Liu
open scoped Topology Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.Boundary
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 4)
local notation "Frame" => (Y ≃L[ℝ] (X × X))
variable {J : Set (X × X)} {U V : Set X} {R T A : Set Y} {e : Frame} {c d : X}

namespace PlanePeak

theorem added (e : Frame) (k : IsCompact J) (v : Convex ℝ J) (base : Body (Prod.fst '' J))
    (ku : IsCompact U) (cu : Convex ℝ U) (nu : U.Nonempty) :
    ∀ᶠ r in residual ℝ, ∀ b : ℝ, b ≠ 0 →
      let u := b • (unit2 0 + r • unit2 1)
      ∀ x, strictPeak J u x → ∀ w : X →L[ℝ] ℂ,
        Tendsto (fun t => Fibre.laplace (verticalSum J U) (jointAxis u w t) /
          (laplace (Prod.fst '' J) (t • u) : ℂ)) atTop (𝓝 (Fibre.laplace (sec4 J x + U) w)) := by
  have eq := verticalSum_base J nu
  have ck : IsCompact (verticalSum J U) :=
    k.add (ku.image (LinearMap.inr ℝ X X).continuous_of_finiteDimensional)
  have cv : Convex ℝ (verticalSum J U) := v.add (cu.linear_image (LinearMap.inr ℝ X X))
  have bd : Body (Prod.fst '' verticalSum J U) := by rwa [eq]
  simpa only [strictPeak,eq,verticalSum_section] using limit e ck cv bd

theorem cross.sections (p : cross J U V) (e : Frame) (k : IsCompact J)
    (v : Convex ℝ J) (base : Body (Prod.fst '' J))
    (ku : IsCompact U) (cu : Convex ℝ U) (nu : U.Nonempty)
    (kv : IsCompact V) (cv : Convex ℝ V) (nv : V.Nonempty) :
    ∀ᶠ r in residual ℝ, let u := unit2 0 + r • unit2 1
      ∀ x y, strictPeak J u x → strictPeak J (-u) y → FourSum U V (sec4 J x) (-sec4 J y) := by
  filter_upwards [added e k v base ku cu nu,added e k v base kv cv nv,
    added e k v base ku.neg cu.neg nu.neg,added e k v base kv.neg cv.neg nv.neg]
      with r a b f g u x y hx hy
  have i := a 1 one_ne_zero
  have j := b 1 one_ne_zero
  have m := f (-1) (by norm_num)
  have n := g (-1) (by norm_num)
  simp only [one_smul,neg_smul] at i j m n
  apply FourSum.swap
  intro w
  have sy := sec4_compact k y
  rw [show -sec4 J y + V = -(sec4 J y + -V) by rw [neg_add,neg_neg],
    show -sec4 J y + U = -(sec4 J y + -U) by rw [neg_add,neg_neg],
    neg_laplace (sy.add kv.neg),neg_laplace (sy.add ku.neg)]
  have l := (i x hx w).mul (n y hy (-w))
  have t := (j x hx w).mul (m y hy (-w))
  refine tendsto_nhds_unique_of_eventuallyEq l t (Eventually.of_forall fun s => ?_)
  have neg : jointAxis (-u) (-w) s = -jointAxis u w s := by
    apply ContinuousLinearMap.ext
    intro z
    change (⟪s • (-u),z.1⟫ : ℂ) + -w z.2 = -((⟪s • u,z.1⟫ : ℂ) + w z.2)
    rw [smul_neg,inner_neg_left,Complex.ofReal_neg,neg_add]
  change Fibre.laplace (verticalSum J U) (jointAxis u w s) / _ *
      (Fibre.laplace (verticalSum J (-V)) (jointAxis (-u) (-w) s) / _) =
    Fibre.laplace (verticalSum J V) (jointAxis u w s) / _ *
      (Fibre.laplace (verticalSum J (-U)) (jointAxis (-u) (-w) s) / _)
  rw [neg,div_mul_div_comm,div_mul_div_comm,p _]

open TopologicalSpace

private theorem common_closed {I : Type} [MetricSpace I] [SeparableSpace I]
    (l h : I → NonemptyCompacts X) (cl : Continuous l) (ch : Continuous h)
    (vl : ∀ i, Convex ℝ (l i : Set X)) (vh : ∀ i, Convex ℝ (h i : Set X))
    (p : ∀ i, cross J (l i) (h i)) (e : Frame) (k : IsCompact J)
    (v : Convex ℝ J) (base : Body (Prod.fst '' J)) :
    ∀ᶠ r in residual ℝ, let u := unit2 0 + r • unit2 1
      ∀ x y, strictPeak J u x → strictPeak J (-u) y →
      ∀ i, FourSum (l i) (h i) (sec4 J x) (-sec4 J y) := by
  obtain ⟨D,count,dense⟩ := exists_countable_dense I
  let good := fun i : I => {r : ℝ | let u := unit2 0 + r • unit2 1
    ∀ x y, strictPeak J u x → strictPeak J (-u) y →
      FourSum (l i) (h i) (sec4 J x) (-sec4 J y)}
  have common : (⋂ i ∈ D, good i) ∈ residual ℝ :=
    (countable_bInter_mem count).mpr fun i _ => (p i).sections e k v base
      (l i).isCompact (vl i) (l i).nonempty (h i).isCompact (vh i) (h i).nonempty
  filter_upwards [common] with r allPairs u x y hx hy q w
  have kx := sec4_compact k x
  have ky := (sec4_compact k y).neg
  have vx : Convex ℝ (sec4 J x) := slice_convex v x
  have vy : Convex ℝ (-sec4 J y) := (slice_convex v y).neg
  have closed := isClosed_eq ((continuous_laplace_add l cl vl kx vx w).mul
    (continuous_laplace_add h ch vh ky vy w)) ((continuous_laplace_add l cl vl ky vy w).mul
    (continuous_laplace_add h ch vh kx vx w))
  apply closure_minimal _ closed (dense q)
  intro i hi
  have hgood : r ∈ good i := mem_iInter₂.mp allPairs i hi
  exact hgood x y hx hy w

/-- Only use density among the pairs which satisfy the exact cross identity.
The planar identity is closed in the two variable summands. -/
theorem uniform_sections (e : Frame) (k : IsCompact J) (v : Convex ℝ J)
    (base : Body (Prod.fst '' J)) :
    ∀ᶠ r in residual ℝ, let u := unit2 0 + r • unit2 1
      ∀ x y, strictPeak J u x → strictPeak J (-u) y →
      ∀ U V : Set X, IsCompact U → Convex ℝ U → U.Nonempty →
        IsCompact V → Convex ℝ V → V.Nonempty → cross J U V →
        FourSum U V (sec4 J x) (-sec4 J y) := by
  let C := {p : NonemptyCompacts X × NonemptyCompacts X //
    Convex ℝ (p.1 : Set X) ∧ Convex ℝ (p.2 : Set X) ∧ cross J p.1 p.2}
  let l := fun p : C => p.val.1
  let h := fun p : C => p.val.2
  have cl : Continuous l := continuous_subtype_val.fst
  have ch : Continuous h := continuous_subtype_val.snd
  have common := common_closed l h cl ch (fun p => p.property.1) (fun p => p.property.2.1)
    (fun p => p.property.2.2) e k v base
  filter_upwards [common] with r test u x y hx hy U V ku cu nu kv cv nv pair
  exact test x y hx hy ⟨(⟨⟨U,ku⟩,nu⟩,⟨⟨V,kv⟩,nv⟩),cu,cv,pair⟩

end PlanePeak

/-- Each of the two small sets may lie in its own translate of the
vertical plane. The large set needs only a full planar projection. -/
theorem FourSum.planar (a : IsCompact A) (va : Convex ℝ A)
    (base : Body (Prod.fst '' (e '' A))) :
    ∀ᶠ r in residual ℝ, let u := unit2 0 + r • unit2 1
      ∀ x y, strictPeak (e '' A) u x → strictPeak (e '' A) (-u) y →
      ∀ {R T : Set Y} {c d : X}, FourSum R T A (-A) →
        IsCompact R → Convex ℝ R → R.Nonempty → (∀ p ∈ R, (e p).1 = c) →
        IsCompact T → Convex ℝ T → T.Nonempty → (∀ p ∈ T, (e p).1 = d) →
        FourSum (Prod.snd '' (e '' R)) (Prod.snd '' (e '' T))
          (sec4 (e '' A) x) (-sec4 (e '' A) y) := by
  have convex {S : Set Y} (cv : Convex ℝ S) : Convex ℝ (e '' S) :=
    cv.linear_image e.toLinearEquiv.toLinearMap
  have fst {S : Set Y} (cv : Convex ℝ S) : Convex ℝ (Prod.snd '' (e '' S)) :=
    (convex cv).linear_image (LinearMap.snd ℝ X X)
  filter_upwards [PlanePeak.uniform_sections e (a.image e.continuous) (convex va) base]
    with r good u x y hx hy R T c d test kr vr nr rc kt vt nt td
  exact good x y hx hy _ _
    ((kr.image e.continuous).image continuous_snd) (fst vr) ((nr.image _).image _)
    ((kt.image e.continuous).image continuous_snd) (fst vt) ((nt.image _).image _)
    (test.plane_cross a kr kt rc td)

end Matheron.Boundary
