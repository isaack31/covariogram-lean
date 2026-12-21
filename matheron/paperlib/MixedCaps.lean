import CapFinite
import CapShifts
import CapTransfer

/-! The mixed planar cross-covariogram problem. The two polygonal
partners need not be centrally symmetric. The product identity is stated
for convolution, so the second body in a cross covariogram is reflected. -/

open MeasureTheory Set Filter Metric FormalMultilinearSeries
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Matheron.SignedCaps
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {A B C D F : Set E} {u v w x : E} {h : ℝ}

open Matheron.FourRays
open scoped Pointwise

variable [MeasurableSpace E] [BorelSpace E]

private theorem paired_peaks (dim : Module.finrank ℝ E = 2)
    (a : Body A) (b : Body B) (c : Body C) (d : Body D)
    (prod : ∀ u, laplace A u * laplace B u = laplace C u * laplace D u)
    (diff : B ≠ D) (fin : F.Finite) (sel : Selects F B D) :
    ∃ S : Set E, S.Finite ∧ ∀ u, H B u = 0 → H D u = 0 → ∃ p ∈ S, H A u = ⟪u,p⟫ := by
  have sum (u) : H A u + H B u = H C u + H D u := Spectrum.sum_support a b c d prod u
  have ne : A ≠ C := by
    rintro rfl
    exact diff (extH b d fun u => add_left_cancel (sum u))
  have rev : Selects ((fun x => -x) '' F) A C := by
    intro u
    obtain ⟨f,hf,ef⟩ := sel u
    refine ⟨-f,⟨f,hf,rfl⟩,?_⟩
    rw [inner_neg_right,← ef]
    linarith only [sum u]
  obtain ⟨P,fp,peak⟩ := finite_peaks dim a c ne (fin.image _) rev
  obtain ⟨Q,fq,base⟩ := finite_peaks dim b d diff fin sel
  refine ⟨P-Q,fp.sub fq,fun u bu du => ?_⟩
  have eq : H A u = H C u := by linarith only [sum u,bu,du]
  obtain ⟨p,hp,ap,mp⟩ := peak u eq
  obtain ⟨q,hq,bq,mq⟩ := base u (bu.trans du.symm)
  have l := mq _ (transfer a b c d prod ap)
  have r := mp _ (transfer b a d c (fun w => by rw [mul_comm,prod,mul_comm]) bq)
  refine ⟨p-q,⟨p,hp,q,hq,rfl⟩,?_⟩
  rw [inner_sub_right]
  linarith only [l,r,eq,bu,du]

/-- One nonpolygon and two opposing polygonal partners suffice for
uniqueness up to opposite translations. -/
theorem mixed (dim : Module.finrank ℝ E = 2)
    (a : Body A) (b : Body B) (c : Body C) (d : Body D)
    (prod : ∀ u, laplace A u * laplace B u = laplace C u * laplace D u)
    (na : ¬ FiniteHull A) (fb : FiniteHull B) (fd : FiniteHull D) :
    ∃ t : E, D = B + {t} ∧ C = A + {-t} := by
  by_contra no
  obtain ⟨P,fp,eb⟩ := fb
  obtain ⟨Q,fq,ed⟩ := fd
  have chart (p q : E) : ∃ S : Set E, S.Finite ∧
      ∀ u, H B u = ⟪u,p⟫ → H D u = ⟪u,q⟫ → ∃ s ∈ S, H A u = ⟪u,s⟫ := by
    have ne : B + {-p} ≠ D + {-q} := by
      intro e
      have eq (u) : H B u - ⟪u,p⟫ = H D u - ⟪u,q⟫ := by
        have h := congrArg (fun K => H K u) e
        simpa only [H_add b,H_add d,inner_neg_right,sub_eq_add_neg] using h
      apply no
      refine ⟨q-p,extH d (shifted b _) (fun u => ?_),extH c (shifted a _) (fun u => ?_)⟩
      · rw [H_add b,inner_sub_right]
        linarith only [eq u]
      · rw [H_add a,inner_neg_right,inner_sub_right]
        have sum : H A u + H B u = H C u + H D u := Spectrum.sum_support a b c d prod u
        linarith only [eq u,sum]
    have sel : Selects ((P-Q) + {q-p}) (B + {-p}) (D + {-q}) := by
      intro u
      obtain ⟨s,hs,us⟩ := hull_support b fp eb u
      obtain ⟨t,ht,ut⟩ := hull_support d fq ed u
      refine ⟨(s-t)+(q-p),⟨s-t,⟨s,hs,t,ht,rfl⟩,_,rfl,rfl⟩,?_⟩
      rw [H_add b,H_add d,inner_add_right,inner_sub_right,inner_sub_right,
        inner_neg_right,inner_neg_right,us,ut]
      ring
    obtain ⟨S,fs,hit⟩ := paired_peaks dim (shifted a p) (shifted b (-p))
      (shifted c q) (shifted d (-q)) (fun v => by rw [paired_shift a b,paired_shift c d,prod])
      ne ((fp.sub fq).add (finite_singleton _)) sel
    refine ⟨(fun s => s-p) '' S,fs.image _,fun u bu du => ?_⟩
    obtain ⟨s,hs,h⟩ := hit u (by rw [H_add b,bu,inner_neg_right,add_neg_cancel])
      (by rw [H_add d,du,inner_neg_right,add_neg_cancel])
    refine ⟨s-p,⟨s,hs,rfl⟩,?_⟩
    rw [H_add a] at h
    rw [inner_sub_right,← h,add_sub_cancel_right]
  choose S fin good using chart
  apply na
  apply finite_of_selector a (fp.biUnion (fun p _ => fq.biUnion (fun q _ => fin p q)))
  intro u
  obtain ⟨p,hp,ep⟩ := hull_support b fp eb u
  obtain ⟨q,hq,eq⟩ := hull_support d fq ed u
  obtain ⟨s,hs,h⟩ := good p q u ep eq
  exact ⟨s,mem_iUnion₂.mpr ⟨p,hp,mem_iUnion₂.mpr ⟨q,hq,hs⟩⟩,h⟩

theorem real_tilt (K : Set E) (v : E) :
    exponentialTransform K (Complex.ofRealCLM.comp (innerSL ℝ v)) = (laplace K v : ℂ) := by
  unfold exponentialTransform laplace
  rw [← integral_complex_ofReal]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => (Complex.ofReal_exp ⟪v,x⟫).symm)

/-- Theorem 2 of the companion note, in the convolution convention.
The other nonpolygon hypothesis follows from the conclusion. -/
theorem mixed_cross (dim : Module.finrank ℝ E = 2)
    (a : Body A) (b : Body B) (c : Body C) (d : Body D)
    (same : Spectrum.crossVolume A (-B) = Spectrum.crossVolume C (-D))
    (na : ¬ FiniteHull A) (fb : FiniteHull B) (fd : FiniteHull D) :
    ∃ t : E, D = B + {t} ∧ C = A + {-t} := by
  refine mixed dim a b c d (fun u => ?_) na fb fd
  let z := Complex.ofRealCLM.comp (innerSL ℝ u)
  have p := Spectrum.cross_product a b z
  rw [same,Spectrum.cross_product c d] at p
  simpa only [z,real_tilt,← Complex.ofReal_mul,Complex.ofReal_inj] using p.symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem centred_translation (a : Body A) (c : Body C)
    (sa : -A = A) (sc : -C = C) (e : C = A + {x}) : C = A := by
  have even {S : Set E} (s : Body S) (sym : -S = S) (u : E) : H S (-u) = H S u := by
    have le (v : E) : H S (-v) ≤ H S v := by
      obtain ⟨y,hy,ey⟩ := attain s (-v)
      have neg : -y ∈ S := sym ▸ (show -y ∈ -S by simpa using hy)
      rw [ey,inner_neg_left]
      simpa only [inner_neg_right] using leH s v neg
    exact le_antisymm (le u) (by simpa only [neg_neg] using le (-u))
  have eq (u) : H C u = H A u + ⟪u,x⟫ := by rw [e,H_add a]
  have h := eq (-x)
  rw [even c sc,even a sa,eq x,inner_neg_left] at h
  have hx : ⟪x,x⟫ = 0 := by linarith only [h]
  have z : x = 0 := inner_self_eq_zero.mp hx
  rw [e,z]
  exact add_zero _

end Matheron.SignedCaps
