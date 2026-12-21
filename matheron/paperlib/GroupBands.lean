import GeometricBands
import UniformLevels

/-! One short band per failed midpoint, and at most one long band
per level. The last date of the long group supplies its only anchor. -/
open MeasureTheory Set Metric
noncomputable section
namespace Matheron.Contact

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  {loc : ℂ → X} {N : ℂ → ℝ → ℝ} {ε C K V : ℝ}
  {J a : ℕ} {z : ℂ}

private theorem charged_of_relation {α : Type} {x : X} {j : ℕ} {S : Set α}
    (T : RadiusTrack μ x) (R : Option ℤ → α → Prop)
    (cover : ∀ b ∈ S, ∃ i, R i b)
    (det : ∀ i b c, R i b → R i c → b = c)
    (pay : ∀ i b, R (some i) b → b ∈ S →
      T.index (i+1/2) ≤ (j:ℝ)+1 ∧ T.failure K V i) :
    Charged μ K V x j S := by
  classical
  choose! code good using cover
  refine ⟨T,code,?_,?_⟩
  · intro b hb c hc eq
    exact det (code c) b c (eq ▸ good b hb) (good c hc)
  · intro b hb i eq
    exact pay i b (eq ▸ good b hb) hb

def PaidBand (μ : Measure X) (loc : ℂ → X) (C : ℝ) (J : ℕ) (z : ℂ) (b : Band N ε) : Prop :=
  J ≤ b.level ∧ ∀ n ∈ b.dates,
    CellWindow μ loc C z b.y b.level n b.left b.gap ∧
    CellWindow μ loc C z b.y b.level (n+1:ℕ) b.right b.gap

theorem collect_cells [IsFiniteMeasure μ] (T : RadiusTrack μ (loc z)) (S : Set ℕ) (L : ℕ → Set ℕ)
    (cover : ∀ n, a ≤ n → stableAt N ε z n ∨ n ∈ S ∨ ∃ j, n ∈ L j)
    (short : ∀ n ∈ S, ∃ b : Band N ε, PaidBand μ loc C J z b ∧ n ∈ b.dates ∧
      T.index ((n:ℝ)+1/2) ≤ (b.level:ℝ)+1 ∧ T.failure K V n)
    (long : ∀ j, (L j).Nonempty → ∃ b : Band N ε, PaidBand μ loc C J z b ∧
      b.level = j ∧ ∀ n ∈ L j, n ∈ b.dates) :
    CellCover μ loc N ε C K V J a z := by
  let I := {j | (L j).Nonempty}
  choose s hs ms ps fs using fun n : S => short n n.property
  choose l hl el ml using fun j : I => long j j.property
  let G := range s ∪ range l
  refine ⟨G,?_,?_,?_⟩
  · intro n hn
    rcases cover n hn with stable|small|⟨j,hj⟩
    · exact Or.inl stable
    · exact Or.inr ⟨s ⟨n,small⟩,Or.inl ⟨_,rfl⟩,ms _⟩
    · let i : I := ⟨j,n,hj⟩
      exact Or.inr ⟨l i,Or.inr ⟨i,rfl⟩,ml i n hj⟩
  · intro j
    let R (i : Option ℤ) (b : Band N ε) :=
      (∃ n : S, i = some (n.val:ℤ) ∧ s n = b) ∨ (∃ k : I, i = none ∧ k.val = j ∧ l k = b)
    apply charged_of_relation T R
    · rintro b ⟨(⟨n,rfl⟩|⟨k,rfl⟩),hb⟩
      · exact ⟨_,Or.inl ⟨n,rfl,rfl⟩⟩
      · exact ⟨none,Or.inr ⟨k,rfl,(el k).symm.trans hb,rfl⟩⟩
    · rintro i b c (⟨n,rfl,rfl⟩|⟨k,rfl,hk,rfl⟩) (⟨m,e,rfl⟩|⟨p,e,hp,rfl⟩)
      · exact congrArg s (Subtype.ext (Int.ofNat_inj.mp (Option.some.inj e)))
      · contradiction
      · contradiction
      · exact congrArg l (Subtype.ext (hk.trans hp.symm))
    · rintro i b (⟨n,e,rfl⟩|⟨k,e,_⟩) hb
      · have h := ps n
        rw [hb.2] at h
        rw [Option.some.inj e]
        exact ⟨by simpa using h,fs n⟩
      · contradiction
  · rintro b (⟨n,rfl⟩|⟨j,rfl⟩)
    · exact hs n
    · exact hl j

def ComparisonAt (N : ℂ → ℝ → ℝ) (ε : ℝ) (z : ℂ) (r a b : ℝ) : Prop :=
  ∃ (y : ℂ) (q : ℕ), dist z y ≤ r ∧ circleCount N ε y a q ∧ circleCount N ε y b q

theorem short_band {n j : ℕ} (hj : J ≤ j) (site : ShortSite μ (loc z) n j)
    (cmp : ComparisonAt N ε z (C*Real.exp (-(n:ℝ)+3*j/2)) (n-1/2) (n+3/2)) :
    ∃ b : Band N ε, PaidBand μ loc C J z b ∧ n ∈ b.dates ∧ b.level = j := by
  obtain ⟨y,q,xy,lo,hi⟩ := cmp
  let b : Band N ε := ⟨j,{n},by simp,y,n-1/2,n+3/2,q,lo,hi,1/2,by norm_num,
    by intro i h; obtain rfl := Finset.mem_singleton.mp h; linarith,
    by intro i h; obtain rfl := Finset.mem_singleton.mp h; push_cast; linarith⟩
  refine ⟨b,⟨hj,?_⟩,Finset.mem_singleton_self _,rfl⟩
  intro i hi
  obtain rfl := Finset.mem_singleton.mp hi
  dsimp only [b]
  constructor
  · exact Or.inl ⟨i,site,le_rfl,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,xy⟩
  · push_cast
    exact Or.inl ⟨i,site,le_rfl,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,xy⟩

theorem long_band [IsFiniteMeasure μ] {S : Set ℕ} {d : ℕ → ℕ} {j : ℕ} (ne : S.Nonempty)
    (large : ∀ n ∈ S, 4 ≤ d n) (group : ∀ n ∈ S, AtLevel μ (loc z) n (d n) j)
    (small : ∀ n ∈ S, μ.real (ball (loc z) (Real.exp (-(n:ℝ) + d n - 1/2))) ≤
      Real.exp (-(d n:ℝ)))
    (anchor : ∀ n ∈ S, J ≤ j ∧ ComparisonAt N ε z
      (C*Real.exp (-(n:ℝ)+2*d n)) (n-4*(d n:ℝ)) (n+4*(d n:ℝ))) :
    ∃ b : Band N ε, PaidBand μ loc C J z b ∧ b.level = j ∧ ∀ n ∈ S, n ∈ b.dates := by
  classical
  obtain ⟨k,hk,h⟩ := last_in_group μ ne large group small
  obtain ⟨hj,y,q,xy,left,right⟩ := anchor k hk
  let D := (Finset.range (k+1)).filter (· ∈ S)
  have mem (i : ℕ) : i ∈ D ↔ i ∈ S := by
    simp only [D,Finset.mem_filter,Finset.mem_range]
    exact ⟨And.right,fun p => ⟨Nat.lt_succ_iff.mpr (h i p).1,p⟩⟩
  have bound (i : ℕ) (hi : i ∈ D) : (i:ℝ) ≤ k ∧ (k:ℝ) ≤ i+3*(d k:ℝ) := by
    obtain ⟨lo,up,_⟩ := h i ((mem i).mp hi)
    exact ⟨by exact_mod_cast lo,by exact_mod_cast up⟩
  have hd : 1 ≤ d k := le_trans (by decide : 1 ≤ 4) (large k hk)
  have pd : 1 ≤ (d k:ℝ) := by exact_mod_cast hd
  let b : Band N ε := ⟨j,D,⟨k,(mem k).mpr hk⟩,y,k-4*(d k:ℝ),k+4*(d k:ℝ),q,left,right,d k,
    by linarith,by intro i hi; linarith [(bound i hi).2],
    by intro i hi; push_cast; linarith [(bound i hi).1]⟩
  refine ⟨b,⟨hj,?_⟩,rfl,fun i hi => (mem i).mpr hi⟩
  intro i hi
  obtain ⟨lo,up⟩ := bound i hi
  dsimp only [b]
  push_cast
  constructor
  · exact Or.inr ⟨k,d k,hd,group k hk,le_rfl,⟨by linarith,by linarith⟩,⟨le_rfl,by linarith⟩,xy⟩
  · exact Or.inr ⟨k,d k,hd,group k hk,le_rfl,⟨by linarith,by linarith⟩,⟨by linarith,le_rfl⟩,xy⟩

end Matheron.Contact
