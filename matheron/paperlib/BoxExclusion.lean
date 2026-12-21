import BoxArea
import BoxTest
import OppositeFibres
import SingleContact

/-! Compare the two thickened sections at the same base point.
Only the sum of the tests has to be positive on each cap. -/
open Set MeasureTheory Module Matheron.Boundary Matheron.Liu
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace Matheron.DoubleTilt.Rectangles
local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "flipE" => ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
variable {H : Set (X × W)} {T C D : Set W} {u : X} {v w : W} {a b p q : ℝ}

def BoxTests (H : Set (X × W)) (T C : Set W) (u : X) :=
  let J := verticalSum H C
  IsCompact C ∧ C.Nonempty ∧ LineCancellations C J ∧ fits J (T+C) ∧
  (∃ s d, tightFace J (T+C) u s ∧ tightFace J (T+C) (-u) d) ∧
  ∀ r, detectable J (T+C) r

private theorem flip_box {W : Type} {S : Set W} {f : W → ℝ × ℝ} (hf : f '' S = box a b) :
    (fun z => Prod.swap (f z)) '' S = box b a := by
  rw [← image_image Prod.swap f S,hf]
  ext ⟨x,y⟩
  constructor
  · rintro ⟨⟨r,s⟩,mem,eq⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (s,r) = (x,y) from eq)
    exact ⟨mem.2,mem.1⟩
  exact fun mem => ⟨(y,x),⟨mem.2,mem.1⟩,rfl⟩

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
private theorem sub_thick {x : X} {r : W} (sub : shifted T r ⊆ sliceAt H x) (A : Set W) :
    shifted (T+A) r ⊆ sliceAt (verticalSum H A) x := by
  rw [sliceAt,verticalSum_section]
  rintro _ ⟨_,⟨z,hz,y,hy,rfl⟩,rfl⟩
  exact ⟨_,sub ⟨z,hz,rfl⟩,y,hy,show z-r+y = z+y-r by abel⟩

theorem no_box_tests (dim : finrank ℝ W = 2) (e : W ≃L[ℝ] (ℝ × ℝ))
    (pa : 0 < a) (pb : 0 < b) (pp : 0 < p) (pq : 0 < q)
    (ht : e '' T = box a b)
    (hc : (fun z => e (z+v)) '' C = box p 0) (hd : (fun z => e (z+w)) '' D = box 0 q)
    (base : Body (Prod.fst '' H)) (k : IsCompact H) (cv : Convex ℝ H)
    (kt : IsCompact T) (nt : T.Nonempty) (fit : fits H T)
    (left : BoxTests H T C u) (right : BoxTests H T D u) : False := by
  obtain ⟨kc,nc,lc,fc,⟨s,t,ps,mt⟩,dc⟩ := left
  obtain ⟨kd,nd,ld,fd,⟨l,m,pl,mm⟩,dd⟩ := right
  let J := verticalSum H C
  let K := verticalSum H D
  have kj : IsCompact J := k.add (kc.image (LinearMap.inr ℝ X W).continuous_of_finiteDimensional)
  have kk : IsCompact K := k.add (kd.image (LinearMap.inr ℝ X W).continuous_of_finiteDimensional)
  have eq : Prod.fst '' J = Prod.fst '' H := verticalSum_base H nc
  have same : Prod.fst '' K = Prod.fst '' J := (verticalSum_base H nd).trans eq.symm
  have bj : Body (Prod.fst '' J) := eq.symm ▸ base
  have bk : Body (Prod.fst '' K) := same.symm ▸ bj
  obtain ⟨κ,hκ,bound⟩ := box_area dim e pa pb pp pq ht hc hd (k.image continuous_snd)
  have half := half_pos hκ
  obtain ⟨g,G,sg⟩ := strip_test e pa pb pp ht hc bj kj (kt.add kc) (nt.add nc)
    lc fc ps mt dc half
  obtain ⟨h,R,sh⟩ := strip_test (e.trans flipE) pb pa pq (flip_box ht) (flip_box hd)
    bk kk (kt.add kd) (nt.add nd) ld fd pl mm dd half
  have cap (n : X) (i j : W) (ci : tightFace J (T+C) n i) (dj : tightFace K (T+D) n j) :
      ∃ c > (0:ℝ), ∃ a < bj.support 0 n, ∀ x ∈ Prod.fst '' J, a < ⟪n,x⟫ →
        c * excessMass J (T+C) x ≤ sectionTest J i g x + sectionTest K j h x := by
    obtain ⟨r,hr,L⟩ := strip_lower e pb bj kj (kt.add kc) (nt.add nc) ci G.cont (G.zero i) sg
    obtain ⟨s,hs,M⟩ := strip_lower (e.trans flipE) pa bk kk (kt.add kd) (nt.add nd)
      dj R.cont (R.zero j) sh
    have supp : bk.support 0 n = bj.support 0 n := by
      change supportValue (Prod.fst '' K) 0 n = supportValue (Prod.fst '' J) 0 n
      rw [same]
    refine ⟨_,half,max r s,max_lt hr (hs.trans_eq supp),?_⟩
    intro x hx ax
    obtain ⟨y,sub⟩ := fit x (eq ▸ hx)
    have subC := sub_thick sub C
    have subD := sub_thick sub D
    have lC := L x hx ((le_max_left _ _).trans_lt ax) y subC
    have lD := M x (same.symm ▸ hx) ((le_max_right _ _).trans_lt ax) y subD
    have bd := bound (sliceAt H x) y (slice_convex cv x) (sliceAt_compact k x)
      (fun z hz => ⟨(x,z),hz,rfl⟩) sub
    have mass : volume.real (sliceAt J x \ shifted (T+C) y) = excessMass J (T+C) x := by
      rw [measureReal_sdiff subC (shifted_compact (kt.add kc) y).measurableSet
        (sliceAt_compact kj x).measure_lt_top.ne,shifted_volume]
      rfl
    rw [← mass]
    refine le_trans ?_ (add_le_add lC lD)
    let A := sliceAt J x \ shifted (T+C) y
    let B := sliceAt K x \ shifted (T+D) y
    have both : κ * (volume.real A + volume.real B) ≤
        volume.real {z ∈ A | |(e (z+y+v)).2| ≤ b/2} +
        volume.real {z ∈ B | |(e (z+y+w)).1| ≤ a/2} := by
      unfold A B J K sliceAt
      rw [verticalSum_section,verticalSum_section]
      exact bd
    change κ/2 * volume.real A ≤
      (volume.real {z ∈ A | |(e (z+y+v)).2| ≤ b/2} - κ/2 * volume.real A) +
      (volume.real {z ∈ B | |(e (z+y+w)).1| ≤ a/2} - κ/2 * volume.real B)
    linarith only [both,mul_nonneg hκ.le (measureReal_nonneg (μ := volume) (s := B))]
  exact G.exclude_pair R bj same kj kk (dc _) (dc _) (cap _ _ _ ps pl) (cap _ _ _ mt mm)

end Matheron.DoubleTilt.Rectangles
