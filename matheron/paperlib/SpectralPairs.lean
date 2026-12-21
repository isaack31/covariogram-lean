import SpectralBranches
import AreaGrid
import FourSums
import DualFourier

/-! Reconstruction from analytic radial laws. The hypotheses on the
branches concern the transforms of the actual planar bodies. Building
these laws from chord lengths is a separate step. -/
open Set MeasureTheory ConvexBody Matheron.Mean Matheron.Boundary
open scoped Pointwise
noncomputable section
namespace Matheron.Spectrum

local notation "U" => ({0}ᶜ : Set Plane)

theorem punctured_connected : IsConnected U := by
  apply isConnected_compl_singleton_of_one_lt_rank
  apply Module.one_lt_rank_of_one_lt_finrank
  rw [finrank_euclideanSpace_fin]
  decide

theorem eq_support {K L : Figure} (h : ∀ u ∈ U, K.innerSupportFun u = L.innerSupportFun u) :
    K = L := by
  refine eq_iff_supportFun_eq.mpr (funext fun f => ?_)
  obtain ⟨u,rfl⟩ := (InnerProductSpace.toDual ℝ Plane).surjective f
  by_cases z : u = 0
  · simp [z]
  rw [← innerSupportFun_eq_supportFun_toDual,← innerSupportFun_eq_supportFun_toDual,h u z]

theorem scale_support (K : Figure) {s : ℝ} (hs : 0 ≤ s) (u : Plane) :
    (s • K).innerSupportFun u = s * K.innerSupportFun u := by
  rw [← Convex.supportFun_eq_innerSupportFun,← Convex.supportFun_eq_innerSupportFun,
    coe_smul,Convex.supportFun_smul_set_of_nonneg K.nonempty K.isCompact.isBounded hs]

private theorem square (K : Figure) {s : ℝ} (hs : 0 ≤ s) :
    area (s • K) = s^2 * area K := by
  rw [← diag (s • K),scale_right _ _ hs,swap,scale_right _ _ hs,diag]
  ring

def frequency (u : Plane) (t : ℝ) :=
  (Complex.I * (↑(Real.pi * t) : ℂ)) • Liu.axis u

/-- Exhaustion of the positive Fourier zeros by analytic branches. -/
structure RadialLaw (K : Figure) extends Bands U K.innerSupportFun where
  roots : ∀ u ∈ U, ∀ t : ℝ, 0 < t →
    (Fibre.laplace (K : Set Plane) (frequency u t) = 0 ↔ ∃ j, t = r j u)

variable {A B C D : Figure}

private theorem reverse_scale (K L : Figure) {s : ℝ} (hs : 0 < s)
    (same : ∀ u ∈ U, K.innerSupportFun u = s * L.innerSupportFun u) :
    ∃ c : ℝ, 0 < c ∧ L = c • K := by
  refine ⟨s⁻¹,inv_pos.mpr hs,eq_support (fun u hu => ?_)⟩
  rw [scale_support K (inv_nonneg.mpr hs.le),same u hu,inv_mul_cancel_left₀ hs.ne']

/-- Each component on the left is a positive dilate of some component
on the right. No direction-independent assignment of roots is assumed. -/
theorem RadialLaw.dilate (a : RadialLaw A) (b : RadialLaw B) (c : RadialLaw C)
    (inc : ∀ u ∈ U, ∀ t : ℝ, 0 < t →
      Fibre.laplace (C : Set Plane) (frequency u t) = 0 →
      Fibre.laplace (A : Set Plane) (frequency u t) *
        Fibre.laplace (B : Set Plane) (frequency u t) = 0) :
    (∃ s : ℝ, 0 < s ∧ C = s • A) ∨ ∃ s : ℝ, 0 < s ∧ C = s • B := by
  have pick := c.toBands.alternative a.toBands b.toBands isOpen_compl_singleton punctured_connected
  apply Or.imp (fun ⟨_,hs,h⟩ => reverse_scale A C hs h)
    (fun ⟨_,hs,h⟩ => reverse_scale B C hs h) (pick ?_)
  intro n u hu
  have pos : 0 < c.r n u := by
    have low := (c.bounds n u hu).1
    exact pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) low) (c.pos u hu).le
  have z := inc u hu _ pos ((c.roots u hu _ pos).mpr ⟨n,rfl⟩)
  rwa [mul_eq_zero,a.roots u hu _ pos,b.roots u hu _ pos] at z

private theorem two_dilates (a : RadialLaw A) (b : RadialLaw B)
    (pa : 0 < area A) (pb : 0 < area B)
    (sum : A + B = C + D) (vol : area A * area B = area C * area D)
    {s : ℝ} (hs : 0 < s) (cs : C = s • A)
    (dil : (∃ t : ℝ, 0 < t ∧ D = t • A) ∨ ∃ t : ℝ, 0 < t ∧ D = t • B) :
    (A = C ∧ B = D) ∨ (A = D ∧ B = C) := by
  have eq (u : Plane) := congrArg (fun K : Figure => K.innerSupportFun u) sum
  simp only [innerSupportFun_add,cs,scale_support A hs.le] at eq
  by_cases one : s = 1
  · have ac : A = C := by rw [cs,one,one_smul]
    exact Or.inl ⟨ac,eq_support fun u _ => by simpa [one] using eq u⟩
  rcases dil with ⟨t,ht,td⟩|⟨t,ht,td⟩
  · simp only [td,scale_support A ht.le] at eq
    have lin (u : Plane) : B.innerSupportFun u = (s+t-1) * A.innerSupportFun u := by
      linarith only [eq u]
    obtain ⟨u,hu⟩ := punctured_connected.nonempty
    have pos := pos_of_mul_pos_left ((lin u) ▸ b.pos u hu : 0 < (s+t-1) * A.innerSupportFun u)
      (a.pos u hu).le
    have ba : B = (s+t-1) • A := eq_support fun v _ => (lin v).trans (scale_support A pos.le v).symm
    rw [ba,cs,td,square A pos.le,square A hs.le,square A ht.le] at vol
    have sq : (s+t-1)^2 = (s*t)^2 := by
      apply mul_right_cancel₀ (pow_ne_zero 2 pa.ne')
      linear_combination vol
    have st : s+t-1 = s*t := (sq_eq_sq₀ pos.le (mul_pos hs ht).le).mp sq
    have t1 := (mul_eq_zero.mp (show (s-1)*(t-1) = 0 by linarith only [st])).resolve_left
      (sub_ne_zero.mpr one)
    rw [sub_eq_zero.mp t1] at td ba
    exact Or.inr ⟨by rw [td,one_smul],by rw [ba,cs,add_sub_cancel_right]⟩
  · rw [cs,td,square A hs.le,square B ht.le] at vol
    have sq : (s*t)^2 = 1^2 := by
      apply mul_right_cancel₀ (mul_ne_zero pa.ne' pb.ne')
      linear_combination -vol
    have st := (sq_eq_sq₀ (mul_pos hs ht).le zero_le_one).mp sq
    have bc : B = C := by
      apply eq_support
      intro u _
      rw [cs,scale_support A hs.le]
      have h := eq u
      rw [td,scale_support B ht.le] at h
      apply mul_left_cancel₀ (sub_ne_zero.mpr one)
      linear_combination s * h + B.innerSupportFun u * st
    right
    refine ⟨eq_support (fun u _ => ?_),bc⟩
    have h := eq u
    rw [bc,cs,scale_support A hs.le] at h
    exact add_right_cancel (h.trans (add_comm _ _))

/-- If the sum, area product and Fourier product agree, the two
unordered pairs coincide under the four radial laws. -/
theorem radial_pair (a : RadialLaw A) (b : RadialLaw B) (c : RadialLaw C) (d : RadialLaw D)
    (pa : 0 < area A) (pb : 0 < area B)
    (sum : A + B = C + D) (vol : area A * area B = area C * area D)
    (prod : ∀ w, Fibre.laplace (A : Set Plane) w * Fibre.laplace (B : Set Plane) w =
      Fibre.laplace (C : Set Plane) w * Fibre.laplace (D : Set Plane) w) :
    (A = C ∧ B = D) ∨ (A = D ∧ B = C) := by
  have dc := a.dilate b d fun _ _ _ _ z => by rw [prod,z,mul_zero]
  rcases a.dilate b c (fun _ _ _ _ z => by rw [prod,z,zero_mul]) with ⟨s,hs,h⟩|⟨s,hs,h⟩
  · exact two_dilates a b pa pb sum vol hs h dc
  rcases two_dilates b a pb pa ((add_comm _ _).trans sum)
    ((mul_comm _ _).trans vol) hs h dc.symm with ⟨i,j⟩|⟨i,j⟩
  · exact Or.inr ⟨j,i⟩
  exact Or.inl ⟨j,i⟩

/-- The nonpolygonal branch of the contact comparison, conditional on
the radial laws for the four sums. This uses actual area and transforms. -/
theorem fourSum_cancel (fs : FourSum (A : Set Plane) C B D)
    (a : RadialLaw (A+B)) (b : RadialLaw (C+D))
    (c : RadialLaw (A+D)) (d : RadialLaw (C+B))
    (pa : 0 < area (A+B)) (pb : 0 < area (C+D)) : A = C ∨ B = D := by
  have sum : A+B+(C+D) = A+D+(C+B) := by ac_rfl
  rcases radial_pair a b c d pa pb sum fs.volumes fs with ⟨i,_⟩|⟨i,_⟩
  · right
    apply eq_support
    intro u _
    have h := congrArg (fun K : Figure => K.innerSupportFun u) i
    simp only [innerSupportFun_add,add_right_inj] at h
    exact h
  left
  apply eq_support
  intro u _
  have h := congrArg (fun K : Figure => K.innerSupportFun u) i
  simp only [innerSupportFun_add,add_left_inj] at h
  exact h

end Matheron.Spectrum
