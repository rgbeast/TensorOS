module

import PC141OS

/-! The physical gap bound in the free stress example has the half factor. -/

open TensorOS TensorOS.Application
open SpinGap.Pilot.Covariance (ranks)

example (m : ℝ) (hm : 0 < m) :
    ∃ x : SchwingerRange ranks, stress PC141.Tensor.Free.rank x ∧
      PC141.Tensor.Excited x.kernels ∧
      spinCut PC141.Tensor.Free.rank x (2*m) ∧ ∀ s : ℝ, 0 < s →
      GridGap x.val s m ∧ ¬GridGap x.val s (2*m) := by
  obtain ⟨x,h,v,k,a⟩ := optimal hm
  refine ⟨x,h,v,k,fun s hs => ⟨(a s hs).1, ?_⟩⟩
  simpa only [one_mul] using (a s hs).2 1 (by norm_num)
