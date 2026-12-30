module

import TensorOS

/-! Import-only client. No structures from a solution file are redefined. -/

open TensorWightman.QFT.ComponentData TensorOS

variable {Tag : Type} {r : Tag → ℕ} {S : Distributions r} {B : Kernels r}

example (e : Euclidean S) (g : OriginalGrowth S ∨ DiagonalGrowth S) :
    ∃! B : Kernels r, FullBoundary S B ∧ WightmanAxioms B ∧ OutputGrowth B :=
  g.elim (tensor_os_original e) (tensor_os_diagonal e)

example : (Euclidean S ∧ LaplaceBound S) ↔ (Euclidean S ∧ SampleBound S) :=
  euclidean_iff.trans sample_correspondence.symm

example (w : WightmanAxioms B) :
    ∃! S : Distributions r, FullBoundary S B ∧ Euclidean S ∧ Reality S :=
  tensor_os_reverse w

example (x : WightmanRange r) : (tensorEquiv r).symm (tensorEquiv r x) = x :=
  (tensorEquiv r).symm_apply_apply x

example (h : Basic S) (p : RealDiagonal.ProbeFamily) :
    (IntegerGrowth p S ↔ OriginalGrowth S) ∧
    (LocalPacketGrowth S ↔ DensityGrowth S) :=
  ⟨integer_growth_iff h p, (local_packet_growth_iff h).trans (density_growth_iff h).symm⟩

example (e : Euclidean S) (g : IntegerGrowth RealDiagonal.ProbeFamily.standard S) :
    ∃! B : Kernels r, FullBoundary S B ∧ WightmanAxioms B ∧ OutputGrowth B :=
  tensor_os_integer e _ g

example (h : Basic S) (p : RealDiagonal.ProbeFamily) (Z : Readings r)
    (he : GridError (readings p S) Z 1) :
    UniformReadings Z ↔ FrequentReadings Z :=
  (perturbed_uniform_iff h p zero_le_one he).trans
    (perturbed_frequent_iff h p zero_le_one he).symm

open TensorOS.RealDiagonal TensorOS.RealDiagonal.Mesh

example (T : Set Tag) (ht : T.Finite) (k : ℕ) : (entries r T k).Finite :=
  entries_finite r ht k

example (h : Basic S) :
    CofinalLevels ProbeFamily.standard S id ↔ AllLevels ProbeFamily.standard S id :=
  (cofinal_levels_iff h _ Filter.tendsto_id).trans (all_levels_iff h _ Filter.tendsto_id).symm

example (e : Euclidean S) (g : CofinalLevels ProbeFamily.standard S id) :
    ∃! B : Kernels r, FullBoundary S B ∧ WightmanAxioms B ∧ OutputGrowth B :=
  tensor_os_levels e g

example (h : Basic S) :
    ¬ OriginalGrowth S ↔ ∃ T : Set Tag, T.Finite ∧
      Filter.Tendsto (growthScore ProbeFamily.standard S id T) Filter.atTop Filter.atTop :=
  growth_failure_iff h _ Filter.tendsto_id

-- Only the arithmetic on a supplied list is executable. These synthetic
-- lists illustrate the threshold at 9, a zero digit, the effect of the
-- cutoff and the irrelevance of order and repetition.
example : scan [(1,3,0)] 12 = 0 := by
  simp only [scan, Nat.fold_succ, Nat.fold_zero]
  decide
example : scan [(1,3,9)] 12 = 1 := by
  simp only [scan, Nat.fold_succ, Nat.fold_zero]
  decide
example : scan [(1,3,10)] 12 = 2 := by
  simp only [scan, Nat.fold_succ, Nat.fold_zero]
  decide
example : scan [(1,3,10)] 1 = 1 := by
  simp only [scan, Nat.fold_succ, Nat.fold_zero]
  decide
example : scan [(1,3,9),(1,3,10),(1,3,9)] 12 = scan [(1,3,10),(1,3,9)] 12 := by
  simp only [scan, Nat.fold_succ, Nat.fold_zero]
  decide
