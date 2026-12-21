import AxialPolygon

/-! The nine chords use rational points
((196−j²)/(196+j²),28j/(196+j²)), j=0,…,9. The last column in
each proof gives an upper bound rounded up to a multiple of 1/10000. -/
open Real MeasureTheory Set
noncomputable section
namespace Matheron.FourRays.Axial

set_option maxHeartbeats 1600000 in
theorem vertical {w : ℝ → ℝ} (h : Axial w 3.87 1.155 1) :
    (∫ s in Ioc (0:ℝ) 1.155, cos (3.87*s)*w s) ≤ 0 := by
  have p0 := start w (3.87:ℝ)
  have p1 := h.step p0 ((196-1^2)/(196+1^2)) (28*1/(196+1^2))
    ((196-1*0)/(14*(2*1-1))) (-3577/10000) (by norm_num [P6])
  have p2 := h.step p1 ((196-2^2)/(196+2^2)) (28*2/(196+2^2))
    ((196-2*1)/(14*(2*2-1))) (-6723/10000) (by norm_num [P6])
  have p3 := h.step p2 ((196-3^2)/(196+3^2)) (28*3/(196+3^2))
    ((196-3*2)/(14*(2*3-1))) (-9042/10000) (by norm_num [P6])
  have p4 := h.step p3 ((196-4^2)/(196+4^2)) (28*4/(196+4^2))
    ((196-4*3)/(14*(2*4-1))) (-10246/10000) (by norm_num [P6])
  have p5 := h.step p4 ((196-5^2)/(196+5^2)) (28*5/(196+5^2))
    ((196-5*4)/(14*(2*5-1))) (-10239/10000) (by norm_num [P6])
  have p6 := h.step p5 ((196-6^2)/(196+6^2)) (28*6/(196+6^2))
    ((196-6*5)/(14*(2*6-1))) (-9173/10000) (by norm_num [P6])
  have p7 := h.step p6 ((196-7^2)/(196+7^2)) (28*7/(196+7^2))
    ((196-7*6)/(14*(2*7-1))) (-7413/10000) (by norm_num [P6])
  have p8 := h.step p7 ((196-8^2)/(196+8^2)) (28*8/(196+8^2))
    ((196-8*7)/(14*(2*8-1))) (-5421/10000) (by norm_num [P6])
  have p9 := h.step p8 ((196-9^2)/(196+9^2)) (28*9/(196+9^2))
    ((196-9*8)/(14*(2*9-1))) (-3603/10000) (by norm_num [P6])
  exact h.finish p9 (by norm_num)

set_option maxHeartbeats 1600000 in
theorem horizontal {w : ℝ → ℝ} (h : Axial w 4.15 1 1.155) :
    (∫ s in Ioc (0:ℝ) 1, cos (4.15*s)*w s) ≤ 0 := by
  have p0 := start w (4.15:ℝ)
  have p1 := h.step p0 ((196-1^2)/(196+1^2)) (28*1/(196+1^2))
    ((196-1*0)/(14*(2*1-1))) (-4916/10000) (by norm_num [P6])
  have p2 := h.step p1 ((196-2^2)/(196+2^2)) (28*2/(196+2^2))
    ((196-2*1)/(14*(2*2-1))) (-9409/10000) (by norm_num [P6])
  have p3 := h.step p2 ((196-3^2)/(196+3^2)) (28*3/(196+3^2))
    ((196-3*2)/(14*(2*3-1))) (-13046/10000) (by norm_num [P6])
  have p4 := h.step p3 ((196-4^2)/(196+4^2)) (28*4/(196+4^2))
    ((196-4*3)/(14*(2*4-1))) (-15453/10000) (by norm_num [P6])
  have p5 := h.step p4 ((196-5^2)/(196+5^2)) (28*5/(196+5^2))
    ((196-5*4)/(14*(2*5-1))) (-16425/10000) (by norm_num [P6])
  have p6 := h.step p5 ((196-6^2)/(196+6^2)) (28*6/(196+6^2))
    ((196-6*5)/(14*(2*6-1))) (-16032/10000) (by norm_num [P6])
  have p7 := h.step p6 ((196-7^2)/(196+7^2)) (28*7/(196+7^2))
    ((196-7*6)/(14*(2*7-1))) (-14626/10000) (by norm_num [P6])
  have p8 := h.step p7 ((196-8^2)/(196+8^2)) (28*8/(196+8^2))
    ((196-8*7)/(14*(2*8-1))) (-12730/10000) (by norm_num [P6])
  have p9 := h.step p8 ((196-9^2)/(196+9^2)) (28*9/(196+9^2))
    ((196-9*8)/(14*(2*9-1))) (-10855/10000) (by norm_num [P6])
  exact h.finish p9 (by norm_num)

end Matheron.FourRays.Axial
