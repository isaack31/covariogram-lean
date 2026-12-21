import ChordDerivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Plane coordinates for the support of an upper graph. -/
open Set MeasureTheory Filter
open scoped Pointwise Topology
noncomputable section
namespace Matheron.Profile
local notation "P" => ℝ × ℝ

structure Width (K : Set P) (R : ℝ) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  nn : 0 ≤ R
  image : Prod.fst '' K = Icc (-R) R

def roof (K : Set P) (s : ℝ) := sSup {y : ℝ | (s,y) ∈ K}
def supAt (K : Set P) (t : ℝ) := sSup ((fun z : P => t*z.1+z.2) '' K)
def absc (K : Set P) (t : ℝ) := derivWithin (supAt K) (Ici t) t
def height (K : Set P) := supAt K 0 + supAt (-K) 0
def deficit (R t x : ℝ) := if 0 ≤ t then R-x else R+x
def hinge (s t x : ℝ) := if 0 ≤ t then max 0 (s-x) else max 0 (x-s)
def face (K : Set P) (R N : ℝ) := supAt K N + supAt K (-N) - 2*R*N
def trunc (K : Set P) (N s : ℝ) :=
  supAt K 0 - ∫ t in Icc (-N) N, hinge s t (absc K t)
def oscillation (K : Set P) (R r N : ℝ) :=
  r * Real.sin (r*R) * face K R N +
  ∫ t in Icc (-N) N, Real.cos (r * absc K t) - Real.cos (r*R)
def moment (K : Set P) (r : ℝ) := ∫ z in K, Real.cos (r * z.1)

variable {K L : Set P} {R S : ℝ}

theorem Width.nonempty (k : Width K R) : K.Nonempty := by
  obtain ⟨x,hx,_⟩ := (show (0:ℝ) ∈ Prod.fst '' K by
    rw [k.image]; exact ⟨neg_nonpos.mpr k.nn,k.nn⟩)
  exact ⟨x,hx⟩

theorem Width.neg (k : Width K R) : Width (-K) R := by
  refine ⟨k.compact.neg,k.convex.neg,k.nn,?_⟩
  ext x
  have iff : x ∈ Prod.fst '' (-K) ↔ -x ∈ Prod.fst '' K := by
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨-z,hz,rfl⟩
    rintro ⟨z,hz,eq⟩
    exact ⟨-z,neg_mem_neg.mpr hz,by rw [Prod.fst_neg,eq,neg_neg]⟩
  rw [iff,k.image]
  simp only [mem_Icc,neg_le_neg_iff]
  constructor <;> rintro ⟨l,h⟩ <;> constructor <;> linarith

theorem Width.add (k : Width K R) (l : Width L S) : Width (K+L) (R+S) := by
  refine ⟨k.compact.add l.compact,k.convex.add l.convex,add_nonneg k.nn l.nn,?_⟩
  have eq : Prod.fst '' (K+L) = Prod.fst '' K + Prod.fst '' L :=
    image_add (LinearMap.fst ℝ ℝ ℝ)
  rw [eq,k.image,l.image,Icc_add_Icc (neg_le_self k.nn) (neg_le_self l.nn),neg_add]

theorem Width.attains (k : Width K R) (t : ℝ) : ∃ z ∈ K, t*z.1+z.2 = supAt K t :=
  (k.compact.image (show Continuous (fun z : P => t*z.1+z.2) by fun_prop)).sSup_mem
    (k.nonempty.image _)

theorem Width.le_sup (k : Width K R) (t : ℝ) {z : P} (hz : z ∈ K) : t*z.1+z.2 ≤ supAt K t :=
  le_csSup (k.compact.image (show Continuous (fun z : P => t*z.1+z.2) by fun_prop)).bddAbove
    (mem_image_of_mem _ hz)

theorem Width.sup_add (k : Width K R) (l : Width L S) (t : ℝ) :
    supAt (K+L) t = supAt K t + supAt L t := by
  apply le_antisymm
  · obtain ⟨_,⟨x,hx,y,hy,rfl⟩,eq⟩ := (k.add l).attains t
    rw [← eq,Prod.fst_add,Prod.snd_add,mul_add,add_add_add_comm]
    exact add_le_add (k.le_sup t hx) (l.le_sup t hy)
  obtain ⟨x,hx,ex⟩ := k.attains t
  obtain ⟨y,hy,ey⟩ := l.attains t
  rw [← ex,← ey,add_add_add_comm,← mul_add]
  exact (k.add l).le_sup t (add_mem_add hx hy)

theorem Width.face_nonneg (k : Width K R) (N : ℝ) :
    0 ≤ face K R N + face (-K) R N := by
  obtain ⟨x,hx,ex⟩ : R ∈ Prod.fst '' K := k.image.symm ▸ right_mem_Icc.mpr (neg_le_self k.nn)
  obtain ⟨y,hy,ey⟩ : -R ∈ Prod.fst '' K := k.image.symm ▸ left_mem_Icc.mpr (neg_le_self k.nn)
  have f := k.neg.le_sup N (neg_mem_neg.mpr hy)
  have g := k.neg.le_sup (-N) (neg_mem_neg.mpr hx)
  have a := k.le_sup N hx
  have b := k.le_sup (-N) hy
  rw [Prod.fst_neg,Prod.snd_neg,ey] at f
  rw [Prod.fst_neg,Prod.snd_neg,ex] at g
  rw [ex] at a
  rw [ey] at b
  unfold face
  linarith only [a,b,f,g]

theorem Width.roof_mem (k : Width K R) {s : ℝ} (hs : s ∈ Icc (-R) R) :
    (s,roof K s) ∈ K := by
  obtain ⟨⟨x,y⟩,h,rfl⟩ : s ∈ Prod.fst '' K := by rwa [k.image]
  let V := {z : ℝ | (x,z) ∈ K}
  have eq : V = Prod.snd '' (K ∩ {z | z.1 = x}) := by
    ext z
    constructor
    · exact fun hz => ⟨(x,z),⟨hz,rfl⟩,rfl⟩
    rintro ⟨⟨a,b⟩,⟨hab,ha⟩,rfl⟩
    change a = x at ha
    exact ha ▸ hab
  have kv : IsCompact V := by
    rw [eq]
    exact (k.compact.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd
  exact kv.sSup_mem ⟨y,h⟩

theorem Width.le_roof (k : Width K R) {s y : ℝ} (h : (s,y) ∈ K) : y ≤ roof K s := by
  refine le_csSup ⟨supAt K 0,?_⟩ (show y ∈ {z : ℝ | (s,z) ∈ K} from h)
  intro z hz
  simpa using k.le_sup 0 (show (s,z) ∈ K from hz)

theorem Width.slice (k : Width K R) {s : ℝ} (hs : s ∈ Icc (-R) R) :
    {y : ℝ | (s,y) ∈ K} = Icc (-roof (-K) (-s)) (roof K s) := by
  have hn : -s ∈ Icc (-R) R := ⟨neg_le_neg hs.2,by linarith [hs.1]⟩
  have lo : (s,-roof (-K) (-s)) ∈ K := by
    simpa using (show -(-s,roof (-K) (-s)) ∈ K from k.neg.roof_mem hn)
  refine Subset.antisymm (fun y hy => ⟨?_,k.le_roof hy⟩) ?_
  · linarith [k.neg.le_roof (show (-s,-y) ∈ -K from neg_mem_neg.mpr (show (s,y) ∈ K from hy))]
  have cv : Convex ℝ {y : ℝ | (s,y) ∈ K} := by
    intro x hx y hy a b ha hb eq
    have h := k.convex (show (s,x) ∈ K from hx) (show (s,y) ∈ K from hy) ha hb eq
    change (a • s+b • s,a • x+b • y) ∈ K at h
    rw [← add_smul,eq,one_smul] at h
    exact h
  exact cv.ordConnected.out lo (k.roof_mem hs)

end Matheron.Profile
