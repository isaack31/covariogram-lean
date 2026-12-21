import ExposedMix
import Reassignment
import EndpointGrid

/-! The reflected part of the unthickened plot is centrally symmetric.
When it is vertical, it can be transferred to the opposite summand. -/
open Set Filter Module Matheron.Contact Matheron.Boundary Matheron.Fibre Matheron.Mean
open scoped Pointwise Topology RealInnerProductSpace
noncomputable section
namespace Matheron.DoubleTilt
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "D" => (X × X)
local notation "R" => (D →ₗ[ℝ] D)
local notation "E" => EuclideanSpace ℝ (Fin 6)
local notation "Coords" => (D × X)
variable {I J H : Set D} {F : Family I} {G : Family J} {r : R} {x u : X} {c : D}

private theorem central_complement {B : Set D} (kj : IsCompact J) (vj : Convex ℝ J)
    (kb : IsCompact B) (nb : B.Nonempty) (sym : -B = B) (id : ∀ y, r (r y) = r y)
    (eq : J+B = mirror r '' (J+B) + {c}) :
    let s := (LinearMap.id : R) - r
    s '' J = -(s '' J) + {s c} := by
  let s := (LinearMap.id : R) - r
  have neg : (fun y => s (mirror r y)) = (fun y => -s y) := by
    funext y
    simp only [s,mirror_apply,map_sub,id,LinearMap.sub_apply,LinearMap.id_apply]
    abel
  have h := congrArg (fun A => s '' A) eq
  change s '' (J+B) = s '' (mirror r '' (J+B) + {c}) at h
  have negIm : (fun y => -s y) '' (J+B) = -(s '' (J+B)) := by
    rw [← image_neg_eq_neg,image_image]
  rw [image_add s,image_add s,image_singleton,image_image,neg,negIm,
    image_add,neg_add,← Set.image_neg s B,sym,add_right_comm _ (s '' B)] at h
  have k := kj.image s.continuous_of_finiteDimensional
  have v := vj.linear_image s
  exact cancel_eq k v (kb.image s.continuous_of_finiteDimensional) (nb.image s)
    (k.neg.add isCompact_singleton) (v.neg.add (convex_singleton _)) h

private theorem mix_decomp (mix : Mix r J) :
    J = r '' J + ((LinearMap.id : R)-r) '' J := by
  ext y
  constructor
  · intro hy
    refine ⟨_,⟨y,hy,rfl⟩,_,⟨y,hy,rfl⟩,?_⟩
    change r y + (y-r y) = y
    abel
  rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
  change r a + (b-r b) ∈ J
  rw [show r a + (b-r b) = b + r (a-b) by rw [map_sub]; abel]
  exact mix a ha b hb

variable {P Q : Set E} {q : E} {a : X}

private theorem removable_lift (ψ : D →ₗ[ℝ] E) (lift : Q = ψ '' J + {q})
    (inc : ∀ z : D, z.1 = 0 → ψ z ∈ directions P)
    (kj : IsCompact J) (vj : Convex ℝ J) (mix : Mix r J)
    (proj : ∀ z, (r z).1 = z.1) (zero : r (0,a) = 0) (na : a ≠ 0)
    (sym : ((LinearMap.id : R)-r) '' J = -(((LinearMap.id : R)-r) '' J) + {c}) (vc : c.1 = 0) :
    Removable Q P := by
  let s := (LinearMap.id : R)-r
  let z := (1/2:ℝ) • c
  have twice : z+z = c := by rw [← add_smul]; norm_num
  let C := s '' J + {-z}
  have neg : -C = C := by
    unfold C
    rw [neg_add,neg_singleton,neg_neg]
    calc
      -(s '' J) + {z} = -(s '' J) + {c} + {-z} := by
        rw [add_assoc,singleton_add_singleton,← twice,add_neg_cancel_right]
      _ = s '' J + {-z} := by rw [← sym]
  let m := ψ.comp r
  refine ⟨m '' J + {ψ z + q},ψ '' C,
    (kj.image m.continuous_of_finiteDimensional).add isCompact_singleton,
    (vj.linear_image m).add (convex_singleton _),
    ((kj.image s.continuous_of_finiteDimensional).add isCompact_singleton).image
      ψ.continuous_of_finiteDimensional,
    ((vj.linear_image s).add (convex_singleton _)).linear_image ψ,
    by rw [← Set.image_neg,neg],?_,?_,?_⟩
  · rintro _ ⟨_,⟨_,⟨x,_,rfl⟩,b,hb,rfl⟩,rfl⟩
    apply inc
    rw [mem_singleton_iff.mp hb]
    simp [s,proj,z,vc]
  · have decomp : ψ '' J = m '' J + ψ '' (s '' J) := by
      calc
        ψ '' J = ψ '' (r '' J + s '' J) := congrArg (fun A => ψ '' A) (mix_decomp mix)
        _ = _ := by rw [image_add,image_image]; rfl
    rw [lift,decomp,show C = s '' J + {-z} from rfl,image_add ψ,image_singleton,map_neg,
      add_add_add_comm (m '' J) _ _ _,singleton_add_singleton,add_right_comm (ψ z) q,
      add_neg_cancel,zero_add]
  · have sub : directions (m '' J + {ψ z + q}) ≤ LinearMap.range m := by
      apply Submodule.span_le.mpr
      rintro _ ⟨_,⟨_,⟨x,_,rfl⟩,b,hb,rfl⟩,_,⟨_,⟨y,_,rfl⟩,d,hd,rfl⟩,rfl⟩
      refine ⟨x-y,?_⟩
      rw [map_sub,mem_singleton_iff.mp hb,mem_singleton_iff.mp hd]
      exact (add_sub_add_right_eq_sub (m x) (m y) (ψ z+q)).symm
    refine (Submodule.finrank_mono sub).trans ?_
    have dim := m.finrank_range_add_finrank_ker
    have ne : LinearMap.ker m ≠ ⊥ := by
      intro bot
      have h : ((0,a):D) ∈ LinearMap.ker m := by
        change ψ (r (0,a)) = 0
        rw [zero,map_zero]
      rw [bot,Submodule.mem_bot] at h
      exact na (congrArg Prod.snd h)
    have nz := mt Submodule.finrank_eq_zero.mp ne
    rw [finrank_prod,finrank_euclideanSpace_fin] at dim
    omega

/-- The extra direction killed by the projection lowers the rank of the
remaining summand even when the centered piece is degenerate. -/
theorem vertical_removal (hj : FullPlot J) (asym : ¬ HasCentre (base J))
    (ψ : D →ₗ[ℝ] E) (lift : Q = ψ '' J + {q})
    (inc : ∀ z : D, z.1 = 0 → ψ z ∈ directions P)
    (i : F.idx) (j : G.idx) (body : Body (F.sets i + G.sets j))
    (id : ∀ y, r (r y) = r y) (zero : r (0,a) = 0) (na : a ≠ 0)
    (mix : Mix r (verticalSum J (F.sets i)))
    (eq : verticalSum J (F.sets i) = mirror r '' verticalSum J (F.sets i) + {c}) :
    Removable Q P := by
  let B := LinearMap.inr ℝ X X '' F.sets i
  have kb : IsCompact B :=
    (F.shape i).isCompact.image (LinearMap.inr ℝ X X).continuous_of_finiteDimensional
  have nb : B.Nonempty := (F.shape i).nonempty.image _
  have vb : Convex ℝ B := (F.shape i).convex.linear_image (LinearMap.inr ℝ X X)
  have sb : -B = B := by
    unfold B
    rw [← Set.image_neg,Family.sets,F.symmetric]
  have proj := base_projection (hj.compact.add kb) (hj.convex.add vb)
    ((hj.full.mono interior_subset).add nb) (by
      change ¬ HasCentre (Prod.fst '' verticalSum J (F.sets i))
      rw [verticalSum_base J (A := F.sets i) (F.shape i).nonempty]
      exact asym) id mix eq (section_vertical_kernel i j body mix)
  refine removable_lift (c := ((LinearMap.id : R)-r) c) ψ lift inc hj.compact hj.convex
    (mix.summand hj.compact hj.convex kb nb) proj zero na
    (central_complement hj.compact hj.convex kb nb sb id eq) ?_
  exact sub_eq_zero.mpr (proj c).symm

end Matheron.DoubleTilt
